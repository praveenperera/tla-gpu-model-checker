---- MODULE ViewConsts ----
\* VIEWs over constants, which -view prints as TLC labels and orders them
EXTENDS Naturals
CONSTANTS B, A
VARIABLES x, y
Init == x = 0 /\ y = 17
Next == x' = x + 1 /\ UNCHANGED y
Inv == x < 2
Tuple == <<B, A, y, x>>
Rec == [yCopy |-> y, xCopy |-> x, const |-> A, nested |-> [z |-> 1, a |-> B]]
====
