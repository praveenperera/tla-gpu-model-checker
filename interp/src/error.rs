//! Why evaluation stopped: an error TLC raises too, or a construct the interpreter does not
//! decide

use std::fmt;

/// An evaluation that did not produce a value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// TLC stops on this too, with this message
    Eval(String),
    /// An Assert whose first argument is FALSE, which TLC stops on with this message and,
    /// computing a successor, an exit code of its own
    Assert(String),
    /// An evaluation error in an operation whose eagerness or order TLC may defer, so TLC
    /// might raise this error too and a handoff must not silently discard it for a pass
    MaybeEval(String),
    /// The interpreter does not evaluate this, so it gives no answer rather than a guess
    Unsupported(String),
}

/// An evaluation's result
pub type R<T> = Result<T, Fault>;

impl Fault {
    pub fn eval(m: impl Into<String>) -> Self {
        Fault::Eval(m.into())
    }

    pub fn maybe_eval(m: impl Into<String>) -> Self {
        Fault::MaybeEval(m.into())
    }

    pub fn unsupported(m: impl Into<String>) -> Self {
        Fault::Unsupported(m.into())
    }

    /// The message
    pub fn message(&self) -> &str {
        match self {
            Fault::Eval(m) | Fault::Assert(m) | Fault::MaybeEval(m) | Fault::Unsupported(m) => m,
        }
    }
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Eval(m) | Fault::Assert(m) => f.write_str(m),
            Fault::MaybeEval(m) | Fault::Unsupported(m) => write!(f, "unsupported: {m}"),
        }
    }
}

impl std::error::Error for Fault {}
