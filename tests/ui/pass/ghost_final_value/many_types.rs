//@check-pass
//@compile-flags: -C debug-assertions=off
// A value may hold more types than Thrust looks at for a ghost, 1024. Nothing here names a ghost,
// so none is left out.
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

struct Many(Thousand, Hundred<10>);

fn first(many: &Many) -> i64 {
    (many.0).0 .0 .0 .0
}

fn main() {}
