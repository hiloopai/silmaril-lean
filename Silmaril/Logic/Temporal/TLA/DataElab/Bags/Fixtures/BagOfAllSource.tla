---- MODULE BagOfAllSource ----
EXTENDS Naturals, Bags

VARIABLE x

B == [n \in {1, 2, 3} |-> n]
d == 0
e == 7
Sum(f) == 99
Tag(n) == <<n, n>>

Identity == BagOfAll(LAMBDA n : n, B)
Merge == BagOfAll(LAMBDA n : n = 1, B)
Shift == BagOfAll(LAMBDA n : n + 10, B)
Named == BagOfAll(Tag, B)
Capture == BagOfAll(LAMBDA n : <<n, d, e>>, B)
Constant == BagOfAll(LAMBDA n : e, B)
LetBound == LET k == 5 IN BagOfAll(LAMBDA n : k, B)
StateMap == BagOfAll(LAMBDA n : x, B)
EmptyMap == BagOfAll(LAMBDA n : n, EmptyBag)
NonFunction == BagOfAll(LAMBDA n : n, TRUE)
ZeroMember == BagOfAll(LAMBDA n : n, [n \in {1} |-> 0])
InfiniteBag == BagOfAll(LAMBDA n : n, SetToBag(Nat))
Nested == CopiesIn(1, BagOfAll(LAMBDA n : n, B))
Primed == BagOfAll(LAMBDA n : x', B)

Init == x = 0
Next == UNCHANGED x
====
