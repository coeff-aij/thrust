//@compile-flags: -Adead_code -C debug-assertions=off

// The companion of a recursive lemma is what `#[thrust_macros::variant]` writes. One written by
// hand that loops would prove its contract without returning.
#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn lemma(x: i64) {}

#[thrust::lemma_rec]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn companion(x: i64) {
    //~^ ERROR: `#[thrust::lemma_rec]` marks the companion
    if x == x {
        loop {}
    }
    lemma(x)
}

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(false)]
fn wrong(x: i64) {
    companion(x)
}

fn main() {}
