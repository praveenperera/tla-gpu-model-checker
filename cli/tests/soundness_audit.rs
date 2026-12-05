//! Adversarial soundness regressions checked against TLC 2.19's verdicts, on the Cranelift JIT
//! and the `rustc` CPU backends, and for the local modules of `shadowing` and the tier-0
//! fixtures of the last four modules on the default backend and the interpreter too: each
//! module holds one bug class that once let a check finish with a wrong answer or a duplicated
//! effect, so the class cannot return unnoticed

#[path = "support/harness.rs"]
mod harness;

#[path = "soundness_audit/support.rs"]
mod support;

#[path = "soundness_audit/multiplicity.rs"]
mod multiplicity;

#[path = "soundness_audit/shadowing.rs"]
mod shadowing;

#[path = "soundness_audit/hostile_text.rs"]
mod hostile_text;

#[path = "soundness_audit/speculative.rs"]
mod speculative;

#[path = "soundness_audit/maps.rs"]
mod maps;

#[path = "soundness_audit/let_effects.rs"]
mod let_effects;

#[path = "soundness_audit/surrogates.rs"]
mod surrogates;

#[path = "soundness_audit/startup_errors.rs"]
mod startup_errors;

#[path = "soundness_audit/temporal_shape.rs"]
mod temporal_shape;
