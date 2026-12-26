struct Count {
    bytes: u64,
}

impl thrust_models::Model for Count {
    type Ty = Count;
}

impl std::hash::Hasher for Count {
    fn finish(&self) -> u64 {
        self.bytes
    }

    fn write(&mut self, _bytes: &[u8]) {}

    #[thrust_macros::requires(i > 10)]
    fn write_u8(&mut self, i: u8) {
        self.bytes = 1;
    }
}

fn main() {}
