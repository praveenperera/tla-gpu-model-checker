---- MODULE InitFit ----
\* warpspec tightens x's range to 0..1 from Inv, so Init's own value falls outside the
\* encoding and generation stops. TLC reports Inv violated in the initial state (exit 12).
\* The stop must be an encoding stop, a candidate bug, never a refusal
EXTENDS Naturals
VARIABLE x
Init == x = 5
Next == x' = x
Spec == Init /\ [][Next]_x
Inv == x < 2
====
