----------------------------- MODULE WaitWake -----------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS
    MAX_GEN,
    MUT_ALLOW_DOUBLE_WAKE,
    MUT_DROP_TOKEN_CHECK,
    MUT_LOST_WAKE

VARIABLES
    park_gen,        \* Current park generation (0..MAX_GEN)
    park_reason,     \* Claimed wake reason: "NONE", "NOTIFY", "TIMEOUT", "CANCEL"
    park_phase,      \* "NOT_PARKING", "PREPARING", "SWITCHING", "PARKED", "RESUMING"
    queue_locked,    \* Wait-queue lock held between park_begin and worker commit()
    enqueued,        \* Number of times coroutine was enqueued for the current park_gen
    pending_wake,    \* Whether an early waker claimed park_state before worker finished switching
    waiter_tok,      \* Token stored on the wait queue (0 = none)
    timer_tok,       \* Token stored on the timer heap (0 = none)
    stale_toks,      \* Set of tokens from earlier park generations (late timer/notify)
    stale_hit,       \* Diagnostic latch: TRUE if a stale token ever mutated current park_state
    premature_hit    \* Diagnostic latch: TRUE if coroutine resumed before switching completed

vars == <<park_gen, park_reason, park_phase, queue_locked, enqueued,
          pending_wake, waiter_tok, timer_tok, stale_toks, stale_hit, premature_hit>>

Reasons == {"NONE", "NOTIFY", "TIMEOUT", "CANCEL"}
Phases  == {"NOT_PARKING", "PREPARING", "SWITCHING", "PARKED", "RESUMING"}

TypeOK ==
    /\ park_gen \in 0..MAX_GEN
    /\ park_reason \in Reasons
    /\ park_phase \in Phases
    /\ queue_locked \in BOOLEAN
    /\ enqueued \in 0..3
    /\ pending_wake \in BOOLEAN
    /\ waiter_tok \in 0..MAX_GEN
    /\ timer_tok \in 0..MAX_GEN
    /\ stale_toks \subseteq 1..MAX_GEN
    /\ stale_hit \in BOOLEAN
    /\ premature_hit \in BOOLEAN

Init ==
    /\ park_gen = 0
    /\ park_reason = "NONE"
    /\ park_phase = "NOT_PARKING"
    /\ queue_locked = FALSE
    /\ enqueued = 0
    /\ pending_wake = FALSE
    /\ waiter_tok = 0
    /\ timer_tok = 0
    /\ stale_toks = {}
    /\ stale_hit = FALSE
    /\ premature_hit = FALSE

\* Coroutine acquires wait-queue lock, calls park_begin(co), and installs waiter + optional timer tokens.
ParkBegin ==
    /\ park_phase = "NOT_PARKING"
    /\ park_gen < MAX_GEN
    /\ LET next_gen == park_gen + 1 IN
       /\ park_gen' = next_gen
       /\ park_reason' = "NONE"
       /\ park_phase' = "PREPARING"
       /\ queue_locked' = TRUE
       /\ enqueued' = 0
       /\ pending_wake' = FALSE
       /\ waiter_tok' = next_gen
       /\ timer_tok' = next_gen
       /\ stale_toks' = IF park_gen > 0 THEN stale_toks \cup {park_gen} ELSE stale_toks
       /\ UNCHANGED <<stale_hit, premature_hit>>

\* Coroutine calls park_timed: writes PH_SWITCHING and switches out to scheduler worker.
ParkSwitch ==
    /\ park_phase = "PREPARING"
    /\ park_phase' = "SWITCHING"
    /\ UNCHANGED <<park_gen, park_reason, queue_locked, enqueued, pending_wake,
                   waiter_tok, timer_tok, stale_toks, stale_hit, premature_hit>>

\* Scheduler worker saves coroutine context, runs commit() releasing queue_locked, and either
\* commits PH_PARKED or immediately re-enqueues if a lockless waker (cancel/timer) already won.
WorkerCommit ==
    /\ park_phase = "SWITCHING"
    /\ queue_locked' = FALSE
    /\ IF pending_wake /\ ~MUT_LOST_WAKE THEN
           /\ park_phase' = "PARKED"
           /\ enqueued' = enqueued + 1
           /\ pending_wake' = FALSE
       ELSE
           /\ park_phase' = "PARKED"
           /\ enqueued' = enqueued
           /\ pending_wake' = FALSE
    /\ UNCHANGED <<park_gen, park_reason, waiter_tok, timer_tok, stale_toks, stale_hit, premature_hit>>

\* Helper: attempt wake_as(tok, reason).
WakeAttempt(tok, reason, needs_lock) ==
    /\ park_gen > 0
    /\ (~needs_lock \/ ~queue_locked)
    /\ LET token_ok == (tok = park_gen) \/ MUT_DROP_TOKEN_CHECK
           claim_ok == (park_reason = "NONE") \/ MUT_ALLOW_DOUBLE_WAKE
       IN
       /\ token_ok
       /\ claim_ok
       /\ park_reason' = reason
       /\ stale_hit' = (stale_hit \/ (tok # park_gen))
       /\ IF park_phase = "PARKED" THEN
              /\ enqueued' = IF enqueued < 3 THEN enqueued + 1 ELSE 3
              /\ pending_wake' = pending_wake
          ELSE IF park_phase \in {"PREPARING", "SWITCHING"} THEN
              \* Early waker won before worker committed PH_PARKED: worker will enqueue on commit.
              /\ enqueued' = enqueued
              /\ pending_wake' = TRUE
          ELSE
              /\ enqueued' = enqueued
              /\ pending_wake' = pending_wake
       /\ UNCHANGED <<park_gen, park_phase, queue_locked, waiter_tok, timer_tok, stale_toks, premature_hit>>

\* Notify waker takes the wait-queue lock and wakes waiter_tok.
WakeNotify ==
    /\ waiter_tok > 0
    /\ WakeAttempt(waiter_tok, "NOTIFY", TRUE)

\* Timer waker fires without wait-queue lock on timer_tok.
WakeTimer ==
    /\ timer_tok > 0
    /\ WakeAttempt(timer_tok, "TIMEOUT", FALSE)

\* Cancel waker fires without wait-queue lock on current park_gen.
WakeCancel ==
    /\ park_phase \in {"PREPARING", "SWITCHING", "PARKED"}
    /\ WakeAttempt(park_gen, "CANCEL", FALSE)

\* Stale timer/notify fires with an old token from a previous park generation.
WakeStale ==
    /\ stale_toks # {}
    /\ \E t \in stale_toks : WakeAttempt(t, "TIMEOUT", FALSE)

\* Worker dequeues the coroutine and resumes it.
Resume ==
    /\ enqueued > 0
    /\ park_phase \in {"PREPARING", "SWITCHING", "PARKED"}
    /\ premature_hit' = (premature_hit \/ (park_phase # "PARKED"))
    /\ park_phase' = "RESUMING"
    /\ enqueued' = enqueued - 1
    /\ UNCHANGED <<park_gen, park_reason, queue_locked, pending_wake,
                   waiter_tok, timer_tok, stale_toks, stale_hit>>

\* Coroutine finishes park cleanup (park_done) and returns to NOT_PARKING.
ParkDone ==
    /\ park_phase = "RESUMING"
    /\ park_phase' = "NOT_PARKING"
    /\ waiter_tok' = 0
    /\ timer_tok' = 0
    /\ UNCHANGED <<park_gen, park_reason, queue_locked, enqueued, pending_wake,
                   stale_toks, stale_hit, premature_hit>>

Done ==
    /\ park_phase = "NOT_PARKING"
    /\ park_gen = MAX_GEN
    /\ UNCHANGED vars

Next ==
    \/ ParkBegin
    \/ ParkSwitch
    \/ WorkerCommit
    \/ WakeNotify
    \/ WakeTimer
    \/ WakeCancel
    \/ WakeStale
    \/ Resume
    \/ ParkDone
    \/ Done

Fairness ==
    /\ WF_vars(ParkSwitch)
    /\ WF_vars(WorkerCommit)
    /\ WF_vars(WakeNotify)
    /\ WF_vars(WakeTimer)
    /\ WF_vars(Resume)
    /\ WF_vars(ParkDone)

Spec == Init /\ [][Next]_vars /\ Fairness

\* Safety invariants:
SingleWakePerPark == enqueued <= 1
NoPrematureResume == ~premature_hit
NoStaleWake       == ~stale_hit

\* Liveness: any parked coroutine whose park_state has been claimed (or is parked) eventually returns to NOT_PARKING.
NoLostWake == (park_phase = "PARKED") ~> (park_phase = "NOT_PARKING")

=============================================================================
