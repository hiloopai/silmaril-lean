---- MODULE SetAlgebra ----
CONSTANTS S, T, U
VARIABLE v

Intersection == S \cap T
Difference == S \ T
Included == S \subseteq T
Power == SUBSET S
Flatten == UNION S
FlattenPower == UNION (SUBSET S)
Flat == S \X T \X U
Nested == S \X (T \X U)

EmptyInter == S \cap {}
EmptyDiff == S \ {}
EmptyIncluded == {} \subseteq S
EmptyExcluded == S \subseteq {}
EmptyPower == SUBSET {}
EmptyUnion == UNION {}
EmptyProduct == S \X {} \X U

StateInter == v \cap S
Step == ((SUBSET (v \ S))') \subseteq (SUBSET (v \cap T))
====
