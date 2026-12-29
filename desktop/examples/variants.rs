//! Lists the kinds of the recurrence engine for recurrence/scripts/ids.py --variants.
fn main() {
    for v in recurrence_lab::selection::catalog() {
        println!("{}", v.id);
    }
}
