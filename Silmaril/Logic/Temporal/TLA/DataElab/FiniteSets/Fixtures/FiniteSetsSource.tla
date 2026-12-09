---- MODULE FiniteSetsSource ----
EXTENDS Naturals, FiniteSets

Duplicate == Cardinality({1, 1, 2}) = 2
Empty == Cardinality({}) = 0
Finite == IsFiniteSet({1, 1, 2})
Infinite == ~IsFiniteSet(Nat)
InfiniteCardinality == Cardinality(Nat)
NonSetFiniteness == IsFiniteSet(TRUE)
NonSetCardinality == Cardinality(TRUE)

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
