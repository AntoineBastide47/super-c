// OS thread spawning (`spawn`) and result joining (`JoinHandle<T>`).
// Each thread and its handle share a two-reference heap `Cell<T>` (atomic `refs` = 2) so the result
// value is moved out by `join` or destroyed exactly once by whichever side drops last after detach.
// Unrecoverable OS thread creation, join, or detach errors panic.
import atomic;
import std::mem::ptr;
import sc_runtime;

/// Shared two-party result cell between an OS thread and its [`JoinHandle`]; internal linkage type.
@no_const
pub struct Cell<T> {
    @counter("cell_guard")
    pub refs: i32, /// atomic reference count (starts at 2: thread + handle)
    pub done: i32, /// atomic flag set to 1 after `value` is initialized
    pub value: T, /// uninitialized until `done == 1`
}

spec fn cell_guard<T>(c: *mut Cell<T>) bool {
    return Global::owns(c, sizeof(Cell<T>), alignof(Cell<T>));
}

fn cell_drop<T>(c: *mut Cell<T>)
    requires rc_share(c, 0, 1)
{
    // AcqRel orders the thread's result write before whichever side frees the cell last.
    let prev = unsafe atomic::sub_i32(&mut (*c).refs, 1, 3);
    if prev != 1 {
        return;
    }
    let mut g = Global {};
    if unsafe atomic::load_i32(&mut (*c).done, 1) == 1 && sizeof(T) != 0 {
        let mut v = unsafe ptr::read_unaligned::<T>(((&(*c).value) as *const T) as *const u8);
        unsafe g.dealloc(c, sizeof(Cell<T>), alignof(Cell<T>));
        let vp = (&mut v) as *mut T;
        vp.free();
        forget(v);
        return;
    }
    unsafe g.dealloc(c, sizeof(Cell<T>), alignof(Cell<T>));
}

/// Heap payload bundling closure `body` and destination `cell` for [`thread_entry`]; internal linkage type.
@no_const
pub struct ThreadPayload<F, T> {
    pub body: F, /// owning closure executed on the spawned OS thread
    pub cell: *mut Cell<T>, /// shared result cell populated on return
}

/// C-ABI thread trampoline invoked by `sc_rt_thread_create`; internal linkage hook for [`spawn`].
///
/// Safety: `arg` must be a uniquely owned `Global` allocation of `ThreadPayload<F, T>` whose `cell`
/// holds one producer reference count unit.
pub unsafe fn thread_entry<F: fn move() T, T>(arg: *mut void) *mut void
    requires Global::owns(arg, sizeof(ThreadPayload<F, T>), alignof(ThreadPayload<F, T>))
    requires rc_share((*(arg as *mut ThreadPayload<F, T>)).cell, 0, 1)
{
    let pp = arg as *mut ThreadPayload<F, T>;
    let c = (*pp).cell;
    sc_runtime::sc_rt_stack_guard_install();
    {
        let f = (*pp).body;
        let mut g = Global {};
        g.dealloc(arg, sizeof(ThreadPayload<F, T>), alignof(ThreadPayload<F, T>));
        (*c).value = f();
    }
    atomic::store_i32(&mut (*c).done, 1, 2);
    cell_drop(c);
    return null;
}

/// Owning handle to a spawned OS thread returning `T`.
///
/// Ownership: [`JoinHandle::join`] consumes the handle and returns `T`; dropping without joining
/// detaches the thread and destroys any unclaimed result when both sides finish.
@no_const
pub struct JoinHandle<T>
    invariant rc_share(self.cell, 0, 1)
{
    handle: *mut void,
    cell: *mut Cell<T>,
}

extend<T> JoinHandle<T> {
    /// Construct a handle from raw substrate parts; internal linkage helper for [`spawn`].
    ///
    /// Safety: `handle` must be a valid joinable thread handle and `cell` must carry one consumer reference.
    pub unsafe fn from_parts(handle: *mut void, cell: *mut Cell<T>) JoinHandle<T>
        requires rc_share(cell, 0, 1)
    {
        return JoinHandle::<T> { handle: handle, cell: cell };
    }
    /// Return `true` if the spawned thread has published its result and released its reference.
    pub fn is_finished(self: &JoinHandle<T>) bool {
        return unsafe atomic::load_i32(&mut (*self.cell).refs, 1) == 1;
    }
    /// Block the calling thread until the spawned thread exits, returning its result.
    ///
    /// Ownership: consumes the handle.
    /// Panics: OS thread join fails or result ownership invariants are violated.
    pub fn join(self: JoinHandle<T>) T {
        let me = self;
        let rc = unsafe sc_runtime::sc_rt_thread_join(me.handle);
        if rc != 0 {
            panic("thread::join: the OS refused to join the thread");
        }
        let c = me.cell;
        forget(me);
        if !unsafe atomic::cas_i32(&mut (*c).refs, 1, 0, false, 1, 1) {
            panic("thread::join: the thread still holds the result after it ended");
        }
        let v = unsafe {
            (*c).value
        };
        let mut g = Global {};
        unsafe g.dealloc(c, sizeof(Cell<T>), alignof(Cell<T>));
        return v;
    }
}

extend<T> JoinHandle<T> as Free {
    pub fn free(self: &mut JoinHandle<T>) {
        if unsafe sc_runtime::sc_rt_thread_detach(self.handle) != 0 {
            panic("thread: the OS refused to detach the thread");
        }
        self.handle = null;
        cell_drop(self.cell);
    }
}

/// Spawn a new OS thread running owning closure `f` and return a [`JoinHandle`] for its result.
///
/// Panics: the OS fails to create a thread (closure captures and result cell are freed first).
pub fn spawn<F: fn move() T + Send + 'static, T: Send>(f: F) JoinHandle<T> {
    let mut g = Global {};
    let c = (unsafe g.alloc(sizeof(Cell<T>), alignof(Cell<T>))) as *mut Cell<T>;
    unsafe (*c).done = 0;
    unsafe (*c).refs = 2;
    let env = (unsafe g.alloc(sizeof(ThreadPayload<F, T>), alignof(ThreadPayload<F, T>))) as *mut ThreadPayload<F, T>;
    unsafe env[0] = ThreadPayload::<F, T> { body: f, cell: c };
    let mut h: *mut void = null;
    let rc = unsafe sc_runtime::sc_rt_thread_create(&mut h, thread_entry::<F, T>, env);
    if rc != 0 {
        let pcell = {
            let payload = unsafe {
                env[0]
            };
            let pc = payload.cell;
            unsafe g.dealloc(env, sizeof(ThreadPayload<F, T>), alignof(ThreadPayload<F, T>));
            pc
        };
        cell_drop(pcell);
        cell_drop(c);
        panic("thread::spawn: the OS cannot create a thread");
    }
    return unsafe JoinHandle::<T>::from_parts(h, c);
}
