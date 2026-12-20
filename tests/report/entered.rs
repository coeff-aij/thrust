// `uncalled` and `uncalled_peer` call only each other, so no checked entry reaches them;
// `entry` is named by no other code and is checked as an entry itself under THRUST_CHECK_UNCALLED_FNS.
fn uncalled(x: i64) -> i64 {
    if x > 0 {
        uncalled_peer(x - 1)
    } else {
        x + 1
    }
}

fn uncalled_peer(x: i64) -> i64 {
    uncalled(x)
}

fn entry(x: i64) -> i64 {
    x + 1
}

fn called(x: i64) -> i64 {
    x + 1
}

fn unused_result(x: i64) -> i64 {
    x + 1
}

fn main() {
    assert!(called(1) == 2);
    let _ = unused_result(1);
}
