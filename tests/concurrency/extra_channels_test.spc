// Tests for `std::parallel::oneshot`, `std::parallel::watch`, and `std::parallel::broadcast`.
import std::parallel::oneshot as oneshot;
import std::parallel::watch as watch;
import std::parallel::broadcast as broadcast;
import std::parallel::runtime as rt;
import std::parallel::sync as sync;
import std::parallel::task as task;
import std::time as time;

@test
fn oneshot_delivers_drops_and_honors_within() {
    let (mut tx, mut rx) = oneshot::channel::<i32>();
    launch || {
        time::sleep(time::Duration::from_millis(10));
        let r = tx.send(42);
        assert(r.is_ok(), "oneshot send succeeds");
        // Second send must reject (strictly one-shot).
        let r2 = tx.send(99);
        assert(r2.is_err(), "second oneshot send rejects");
    };
    assert_eq(rx.recv().unwrap(), 42);

    // Closed/dropped sender wakes waiting receiver with None.
    let (mut tx2, mut rx2) = oneshot::channel::<i32>();
    launch || {
        time::sleep(time::Duration::from_millis(10));
        tx2.close();
    };
    assert(rx2.recv().is_none(), "closed sender yields None");

    // Dropped receiver returns Err(value) to sender.
    let (mut tx3, rx3) = oneshot::channel::<String>();
    {
        let _drop = rx3;
    }
    assert(tx3.is_closed(), "receiver drop marks closed");
    switch tx3.send(String::from_str("keep")) {
        Ok(_) => assert(false, "send should fail when receiver dropped"),
        Err(v) => assert(v.as_str() == "keep", "rejected send returns owned payload"),
    }

    // task::within caps oneshot recv.
    let (_tx4, mut rx4) = oneshot::channel::<i32>();
    let got = task::within(
        time::Duration::from_millis(20),
        || {
            return rx4.recv();
        },
    );
    assert(got.is_none(), "within expires oneshot recv");
    rt::shutdown();
}

@test
fn watch_coalesces_updates_and_notifies_all_subscribers() {
    let (tx, mut rx1) = watch::channel::<i32>(10);
    let mut rx2 = rx1.clone();
    assert_eq(rx1.get(), 10);
    assert(!rx1.has_changed(), "initial version already marked seen");
    assert_eq(tx.receiver_count(), 2);

    // Coalesce multiple updates before rx1 observes.
    assert(tx.send(20), "send returns true while receivers alive");
    assert(tx.send(30), "second send coalesces");
    assert(rx1.has_changed(), "rx1 sees pending update");
    assert(rx1.changed(), "rx1 changed returns true");
    assert_eq(rx1.get(), 30);
    assert(!rx1.has_changed(), "rx1 cleared after changed");

    // rx2 waits concurrently for next update and then observes close.
    let done = sync::WaitGroup::new();
    done.add(1);
    let d2 = done.clone();
    launch || {
        assert(rx2.changed(), "rx2 sees 30");
        assert_eq(rx2.get(), 30);
        assert(rx2.changed(), "rx2 sees 99");
        assert_eq(rx2.get(), 99);
        assert(!rx2.changed(), "rx2 sees false after sender drop");
        d2.done();
    };
    time::sleep(time::Duration::from_millis(15));
    assert(tx.send(99), "publish 99");
    {
        let _drop = tx;
    }
    done.wait();
    assert(rx1.changed(), "rx1 observes final value 99 before close");
    assert_eq(rx1.get(), 99);
    assert(!rx1.changed(), "rx1 sees false after sender drop");
    rt::shutdown();
}

@test
fn broadcast_fanout_backpressure_and_slow_subscriber_drop() {
    let (tx, mut fast) = broadcast::channel::<i32>(2);
    let slow = tx.subscribe();
    assert_eq(tx.receiver_count(), 2);

    // Fill ring to capacity 2.
    switch tx.try_send(1) {
        broadcast::SendResult::Sent => {},
        broadcast::SendResult::Rejected(_) => assert(false, "slot 1 fits"),
    }
    switch tx.try_send(2) {
        broadcast::SendResult::Sent => {},
        broadcast::SendResult::Rejected(_) => assert(false, "slot 2 fits"),
    }
    // Third send must reject non-blocking because ring is full (slow hasn't read).
    switch tx.try_send(3) {
        broadcast::SendResult::Sent => assert(false, "ring is full"),
        broadcast::SendResult::Rejected(v) => assert_eq(v, 3),
    }

    // Fast reads 1 and 2, but ring is STILL full because slow is at seq 0.
    assert_eq(fast.recv().unwrap(), 1);
    assert_eq(fast.recv().unwrap(), 2);
    switch tx.try_send(3) {
        broadcast::SendResult::Sent => assert(false, "still backpressured by slow"),
        broadcast::SendResult::Rejected(v) => assert_eq(v, 3),
    }

    // Launch a sender blocked on backpressure, then drop `slow`: sender must unblock immediately!
    let tx_bg = tx.clone();
    let sent_wg = sync::WaitGroup::new();
    sent_wg.add(1);
    let sw = sent_wg.clone();
    launch || {
        switch tx_bg.send(3) {
            broadcast::SendResult::Sent => {},
            broadcast::SendResult::Rejected(_) => assert(false, "dropping slow unblocks send"),
        }
        sw.done();
    };
    time::sleep(time::Duration::from_millis(15));
    {
        let _drop = slow;
    }
    sent_wg.wait();
    assert_eq(fast.recv().unwrap(), 3);

    tx.close();
    assert(fast.recv().is_none(), "closed and drained returns None");
    rt::shutdown();
}
