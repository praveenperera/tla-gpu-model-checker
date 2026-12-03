---- MODULE AliasShapes ----
\* Counterexamples printed through ALIAS operators whose records TLC orders, chooses or
\* rejects in ways a flat record constructor does not show
EXTENDS Naturals, TLC

CONSTANT MV

VARIABLES x, mv

Init == x = 0 /\ mv = MV

Next == x' = x + 1 /\ mv' = mv

Small == x < 2

Cond == IF x = 1 THEN [z |-> x, a |-> "one"] ELSE [a |-> x, z |-> "other"]

Cased == CASE x = 0 -> [y |-> 0, b |-> x] [] OTHER -> [b |-> x, y |-> 1]

Let == LET r == [z |-> x, a |-> mv] IN r

Nested == [outer |-> [z |-> x, a |-> 1], seq |-> <<[q |-> x, b |-> 2]>>, value |-> mv]

Mk(v) == [z |-> v, a |-> v + 1]

Called == Mk(x)

EmptyFun == [i \in {} |-> x]

EmptyTup == IF x < 0 THEN <<x>> ELSE <<>>

OneLine == [_format |-> "%s=%s", x |-> x, mv |-> mv]

ZeroWidth == [_format |-> "%0s", x |-> x]

Original == [before |-> x]

Replacement == [after |-> x]

Missing == [x |-> x, m |-> IF x = 1 THEN [a |-> 1].missing ELSE 0]

Broken == x = 1 /\ x' = 6 \div (1 - x) /\ UNCHANGED mv

EnabledErr == [x |-> x, e |-> ENABLED Broken]

LaterRefused == IF x = 0 THEN [a |-> x] ELSE [a |-> TLCGet("level")]
====
