---- MODULE TlcInterval ----
EXTENDS Integers
ASSUME 1 .. 3 = {1, 2, 3}
ASSUME 2 .. 1 = {}
ASSUME (-1) .. 1 = {-1, 0, 1}
ASSUME -1 .. 0 = {-1, 0}
ASSUME 1 \in 1 .. 1
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
