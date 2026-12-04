---- MODULE AliasLevel ----
\* an ALIAS reading TLCGet("level"), each trace state's place in its behavior
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 3
Alias == [x |-> x, level |-> TLCGet("level")]
====
