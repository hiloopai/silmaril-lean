---- MODULE TlcInfinityOrder ----
EXTENDS Reals
ASSUME 1 < Infinity
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
