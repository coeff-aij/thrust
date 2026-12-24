//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/sequences/seq_elem_field_facts.rs`: only `0 <=` is known of the field, not `1
// <=`.
use thrust_macros::ensures;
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

#[ensures(forall(|i: Int| 0 <= i && i < (*v).len() ==> (*v)[i].1.raw >= 1))]
fn elem_field(v: &Vec<(Tag, Size)>) {}

#[ensures(forall(|s: Seq<(Tag, Spec)>, i: Int|
    s == (*l).info && 0 <= i && i < s.len() ==> s[i].1.size.raw >= 0))]
fn nested_field(l: &Layout) {}

fn main() {}
