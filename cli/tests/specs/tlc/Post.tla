---- MODULE Post ----
\* A counter with POSTCONDITIONs, which TLC evaluates once the check is done over the run's
\* counts and the counterexample it printed; tests/tlc.rs checks the exit codes, and
\* tests/check.rs what they print
EXTENDS Naturals, FiniteSets, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Small == x < 2
Counted == /\ TLCGet("distinct") = 4
           /\ TLCGet("generated") = 4
           /\ TLCGet("diameter") = 4
           /\ TLCGet("stats").diameter = 4
           /\ TLCGet("stats").queue = 0
           /\ TLCGet("level") = 0
           /\ CounterExample = [state |-> {}, action |-> {}]
Miscounted == TLCGet("distinct") = 3
Undefined == TLCGet("distinct") = CHOOSE n \in {} : TRUE
States == /\ PrintT(ToTrace(CounterExample))
          /\ PrintT(Cardinality(CounterExample.action))
          /\ PrintT({a[2].name : a \in CounterExample.action})
====
