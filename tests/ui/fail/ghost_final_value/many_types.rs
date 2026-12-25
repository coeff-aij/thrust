//@no-rustfix
//@compile-flags: -C debug-assertions=off
// A value may hold more types than Thrust looks at for a ghost, 1024. This one holds a ghost that
// Thrust may leave out, so it is refused whatever the ghost keeps.
use thrust_models::model::Int;
use thrust_models::Ghost;

struct Unit<const A: u8, const B: u8, const C: u8>(i64);

macro_rules! ten_of {
    ($name:ident<$($param:ident),*>, $part:ident) => {
        struct $name<$(const $param: u8),*>(
            $part<$($param,)* 0>, $part<$($param,)* 1>, $part<$($param,)* 2>, $part<$($param,)* 3>,
            $part<$($param,)* 4>, $part<$($param,)* 5>, $part<$($param,)* 6>, $part<$($param,)* 7>,
            $part<$($param,)* 8>, $part<$($param,)* 9>,
        );
    };
}

ten_of!(Ten<A, B>, Unit);
ten_of!(Hundred<A>, Ten);
ten_of!(Thousand<>, Hundred);

struct Many(Ghost<Int>, Thousand, Hundred<10>);

fn first(many: &Many) -> i64 { //~ ERROR: may keep a value whose type holds itself through a `&mut`
    (many.1).0 .0 .0 .0
}

fn main() {}
