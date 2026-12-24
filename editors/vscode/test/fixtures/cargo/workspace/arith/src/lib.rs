pub mod ops;

#[thrust_macros::ensures(result == x + 1)]
pub fn inc(x: i64) -> i64 {
    x + 1
}

pub struct Pair;

impl Pair {
    #[thrust_macros::ensures(result == x * 2)]
    pub fn twice(x: i64) -> i64 {
        x * 2
    }
}

pub trait Scale {
    fn scale(x: i64) -> i64;
}

impl Scale for Pair {
    #[thrust_macros::ensures(result == x * 3)]
    fn scale(x: i64) -> i64 {
        Pair::twice(x) + x
    }
}

#[thrust::callable]
pub fn sextuple(x: i64) -> i64 {
    let y = Pair::twice(Pair::scale(x));
    assert!(y == x * 6);
    y
}
