---- MODULE EvalError_TTrace_1796228397 ----
EXTENDS Sequences, TLCExt, Toolbox, Naturals, TLC, EvalError

_expression ==
    LET EvalError_TEExpression == INSTANCE EvalError_TEExpression
    IN EvalError_TEExpression!expression
----

_trace ==
    LET EvalError_TETrace == INSTANCE EvalError_TETrace
    IN EvalError_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        x = (2)
    )
----

_init ==
    /\ x = _TETrace[1].x
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ x  = _TETrace[i].x
        /\ x' = _TETrace[j].x

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("EvalError_TTrace_1796228397.json", _TETrace)

=============================================================================

 Note that you can extract this module `EvalError_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `EvalError_TEExpression.tla` file takes precedence 
  over the module `EvalError_TEExpression` below).

---- MODULE EvalError_TEExpression ----
EXTENDS Sequences, TLCExt, Toolbox, Naturals, TLC, EvalError

expression == 
    [
        \* To hide variables of the `EvalError` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        x |-> x
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_xUnchanged |-> x = x'
        
        \* Format the `x` variable as Json value.
        \* ,_xJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(x)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_xModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].x # _TETrace[s-1].x
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated binary file.

\*
\*---- MODULE EvalError_TETrace ----
\*EXTENDS IOUtils, TLC, EvalError
\*
\*trace == IODeserialize("EvalError_TTrace_1796228397.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE EvalError_TETrace ----
EXTENDS TLC, EvalError

trace == 
    <<
    ([x |-> 0]),
    ([x |-> 1]),
    ([x |-> 2])
    >>
----


=============================================================================

---- CONFIG EvalError_TTrace_1796228397 ----

INVARIANT
    _inv

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Wed Dec 02 10:19:58 CST 2026