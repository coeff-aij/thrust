fn innocent(x: i64) -> i64 {
    x
}

macro_rules! guilty {
    ($name:ident) => {
        #[thrust_macros::requires(x > 0)]
        fn $name(x: i64) -> i64 {
            assert!(x > 5);
            x
        }
    };
}

guilty!(over_five);

fn main() {
    innocent(1);
}
