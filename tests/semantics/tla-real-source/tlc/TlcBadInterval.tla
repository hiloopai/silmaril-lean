---- MODULE TlcBadInterval ----
EXTENDS Integers
ASSUME TRUE .. 2 = {}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
