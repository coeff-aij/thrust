//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The elements of a sequence have the facts of a value of their type: here `0 <=` of a `u64`
// field of a struct in a tuple, read out of an element of a `Vec`.
use thrust_models::forall;
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

impl Model for Tag {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Tag(u32);

impl Model for Size {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Size {
    raw: u64,
}

impl Model for Spec {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Spec {
    size: Size,
}

impl Model for Layout {
    type Ty = Self;
}

#[derive(PartialEq)]
struct Layout {
    info: Vec<(Tag, Spec)>,
}

#[thrust_macros::ensures(forall(|i: Int| !(0 <= i && i < (*v).len()) || (*v)[i].1.raw >= 0))]
fn elem_field(v: &Vec<(Tag, Size)>) {}

#[thrust_macros::ensures(forall(|s: Seq<(Tag, Spec)>, i: Int|
    !(s == (*l).info && 0 <= i && i < s.len()) || s[i].1.size.raw >= 0))]
fn nested_field(l: &Layout) {}

fn main() {}
