//! The cfg errors TLC stops with before the search (exit 151): a PROPERTY that is the
//! constant FALSE, whether or not Init has a state, and a `<-` replacement by an operator of
//! another arity, whether or not the replaced name is used and for a constant too
//! (TLC 2026.11.28)

use crate::support::{Tlc, assert_tlc};

#[test]
fn every_backend_stops_where_tlc_does_before_the_search() {
    let arity = |what: &str| {
        format!("The configuration file substitutes for {what} of different number of arguments.")
    };
    let false_prop = "The property of Prop is equal to FALSE".to_string();
    let cases = [
        ("PropFalse", false_prop.clone()),
        ("PropFalseEmpty", false_prop),
        ("ArityOverride", arity("F with G")),
        ("ArityUnused", arity("F with G")),
        ("ArityConst", arity("C with G")),
    ];
    for (module, message) in &cases {
        for backend in ["auto", "interp", "jit"] {
            assert_tlc(module, backend, &Tlc::Config(message));
        }
    }
}
