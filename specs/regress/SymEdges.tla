---- MODULE SymEdges ----
\* Down(a) and Down(b) both step back to the initial orbit, which TLC has expanded by then, so
\* it keeps only the first of those transitions: SF on Down(b) then fails on every cycle and
\* the property holds, where keeping both would let a fair cycle violate it
EXTENDS TLC
CONSTANTS a, b
VARIABLES x, phase
P == {a, b}
Init == x \in P /\ phase = "start"
Up == phase = "start" /\ phase' = "loop" /\ UNCHANGED x
Down(p) == phase = "loop" /\ phase' = "start" /\ x' = p
Next == Up \/ \E p \in P : Down(p)
v == <<x, phase>>
Spec == Init /\ [][Next]_v /\ WF_v(Up) /\ \A p \in P : SF_v(Down(p))
Prop == <>[](phase = "start")
Perms == Permutations(P)
====
