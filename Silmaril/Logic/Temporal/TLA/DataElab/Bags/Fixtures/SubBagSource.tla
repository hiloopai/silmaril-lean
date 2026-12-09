---- MODULE SubBagSource ----
EXTENDS Naturals, Bags

\* Caller definitions with the names of the pinned body's LET definitions and
\* bound variables. They do not reach the pinned SubBag.
B == [n \in {1, 2, 3} |-> n]
x == 0
BB == 4
RSB == 5
Combine(a, b) == 6
Biggest == 7
RemoveFromDom(a, f) == 8

Subs == SubBag(B)
EmptySubs == SubBag(EmptyBag)
SingleSubs == SubBag([n \in {5} |-> 2])
HasEmpty == EmptyBag \in SubBag(B)
HasSelf == B \in SubBag(B)
HasPart == [n \in {2, 3} |-> 2] \in SubBag(B)
TooMany == [n \in {2} |-> 3] \in SubBag(B)
AbsentKey == [n \in {4} |-> 1] \in SubBag(B)
ZeroMember == [n \in {1} |-> 0] \in SubBag(B)
NonFunction == SubBag(TRUE)
ZeroBag == SubBag([n \in {1} |-> 0])
BooleanBag == SubBag([n \in {1} |-> TRUE])
InfiniteBag == SubBag(SetToBag(Nat))

VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
