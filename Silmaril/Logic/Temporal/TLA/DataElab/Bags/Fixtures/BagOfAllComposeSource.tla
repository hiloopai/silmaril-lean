---- MODULE BagOfAllComposeSource ----
EXTENDS Naturals, Bags

VARIABLE x

B == [n \in {1, 2, 3} |-> n]
d == 0
e == 7
Sum(f) == 99
Tag(n) == <<n, n>>
Count(G(_), S) == BagCardinality(BagOfAll(G, S))

Merge == BagOfAll(LAMBDA n : n = 1, B)
CopiesFalse == CopiesIn(FALSE, BagOfAll(LAMBDA n : n = 1, B))
CopiesTrue == CopiesIn(TRUE, Merge)
Card == BagCardinality(BagOfAll(LAMBDA n : n = 1, B))
Nest == CopiesIn(TRUE, BagOfAll(LAMBDA t : ~t, BagOfAll(LAMBDA n : n = 1, B)))
NestMap == CopiesIn(3, BagOfAll(LAMBDA n : CopiesIn(n, BagOfAll(LAMBDA m : m, B)), B))
Sub == SetToBag({TRUE, FALSE}) \sqsubseteq BagOfAll(LAMBDA n : n = 1, B)
NotSub == BagOfAll(LAMBDA n : n = 1, B) \sqsubseteq SetToBag({TRUE, FALSE})
Capture == CopiesIn(<<3, 0, 7>>, BagOfAll(LAMBDA n : <<n, d, e>>, B))
LetBound == LET k == 5 IN CopiesIn(<<2, 5>>, BagOfAll(LAMBDA n : <<n, k>>, B))
Through == Count(LAMBDA n : n + 10, B)
ThroughNamed == Count(Tag, B)
IfDefined == IF BagCardinality(BagOfAll(LAMBDA n : n, B)) = 6 THEN 1 ELSE 0
IfStrict == IF FALSE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) ELSE 0
IfSelected == IF BagCardinality(BagOfAll(LAMBDA n : n, B)) = 6
              THEN CopiesIn(3, BagOfAll(LAMBDA n : n, B))
              ELSE BagCardinality(BagOfAll(LAMBDA n : n, TRUE))
IfNested == IF FALSE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE))
            ELSE IF TRUE THEN 2 ELSE CopiesIn(1, BagOfAll(LAMBDA n : n, 0))
IfUndefined == IF TRUE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) ELSE 0
IfConditionUndefined == IF BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) = 0 THEN 0 ELSE 0
IfNonBoolean == IF 1 THEN 0 ELSE 0
Bound == \A k \in {1, 2, 3} : CopiesIn(k, BagOfAll(LAMBDA n : n, B)) = k
BoundOperand == \A k \in {1} : BagCardinality(BagOfAll(LAMBDA n : n + k, B)) = 6
NestedCapture == BagOfAll(LAMBDA n : BagCardinality(BagOfAll(LAMBDA m : <<m, n>>, B)), B)
StateCopies == CopiesIn(x, BagOfAll(LAMBDA n : x, B))
NonFunction == CopiesIn(1, BagOfAll(LAMBDA n : n, TRUE))
ZeroMember == BagCardinality(BagOfAll(LAMBDA n : n, [n \in {1} |-> 0]))
InfiniteBag == CopiesIn(1, BagOfAll(LAMBDA n : n, SetToBag(Nat)))
Primed == BagCardinality(BagOfAll(LAMBDA n : x', B))

Init == x = 0
Next == UNCHANGED x
====
