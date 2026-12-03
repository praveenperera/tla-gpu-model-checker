---- MODULE SymTableau ----
\* A ~> property under SYMMETRY: TLC checks its tableau against the concrete successor, here
\* x = b, not the orbit's stored state x = a, so its verdict depends on its search order and
\* the property is refused
EXTENDS TLC
CONSTANTS a, b
VARIABLES x, phase
P == {a,b}
Init == x \in P /\ phase = "start"
Enter == phase = "start" /\ x' \in P /\ phase' = "loop"
Flip == phase = "loop" /\ x' \in P \ {x} /\ UNCHANGED phase
Next == Enter \/ Flip
Prop == (phase = "loop" /\ x = b) ~> (phase = "start")
Perms == Permutations(P)
====
