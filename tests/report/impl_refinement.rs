trait Gauge {
    #[thrust_macros::requires(offset > 0)]
    #[thrust_macros::ensures(result >= 0)]
    fn read(&self, offset: i64) -> i64;

    #[thrust_macros::requires(step > 0)]
    fn advance(&self, step: i64) -> i64;
}

struct Zero;

impl thrust_models::Model for Zero {
    type Ty = Zero;
}

impl Gauge for Zero {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(result == offset - 5)]
    fn read(&self, offset: i64) -> i64 {
        offset - 5
    }

    #[thrust_macros::requires(step > 10)]
    fn advance(&self, step: i64) -> i64 {
        step
    }
}

fn main() {}
