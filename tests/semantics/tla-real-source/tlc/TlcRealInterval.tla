---- MODULE TlcRealInterval ----
EXTENDS Reals
ASSUME 0.5 .. 2.5 = 1 .. 2
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
