---- MODULE SelectSeqOwnGt ----
EXTENDS Sequences

a > b == a = b
Own == SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
