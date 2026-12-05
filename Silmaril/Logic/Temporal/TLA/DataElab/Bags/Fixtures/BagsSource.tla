---- MODULE BagsSource ----
EXTENDS Naturals, Bags

Both == SetToBag({1, 2}) (+) SetToBag({2})
TwiceTwo == CopiesIn(2, Both) = 2
OnceOne == CopiesIn(1, Both) = 1
Total == BagCardinality(Both) = 3
Absent == CopiesIn(3, Both) = 0
Member == BagIn(2, Both)
NonMember == ~BagIn(3, Both)
EmptyCount == BagCardinality(EmptyBag) = 0
EmptyCopies == CopiesIn(1, EmptyBag) = 0
NonFunctionCardinality == BagCardinality(TRUE)
ZeroCardinality == BagCardinality([e \in {1} |-> 0])
InfiniteCardinality == BagCardinality(SetToBag(Nat))
NonFunctionCopies == CopiesIn(1, TRUE)
NonSetToBag == SetToBag(TRUE)

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
