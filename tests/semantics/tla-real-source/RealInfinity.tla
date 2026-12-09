---- MODULE RealInfinity ----
EXTENDS Reals
InfinityValue == Infinity
NotReal == Infinity \in Real
NotInt == Infinity \in Int
NotFinite == Infinity = 1.5
NotZero == Infinity = 0
SelfEqual == Infinity = Infinity
Below == 1.5 < Infinity
BelowEq == -2 \leq Infinity
Above == Infinity > 0.25
AboveEq == Infinity \geq 7
NotAbove == Infinity < 1.5
NotAboveEq == Infinity \leq -0.5
NotBelow == 3 > Infinity
NotBelowEq == 0.5 \geq Infinity
SelfLeq == Infinity \leq Infinity
SelfGeq == Infinity \geq Infinity
SelfLess == Infinity < Infinity
SelfGreater == Infinity > Infinity
FiniteOrder == 0.5 < 1
IntegerOrder == 2 \leq 3
BadLeft == Infinity \leq {}
BadRight == TRUE \leq Infinity
SumInfinity == Infinity + 1
NegInfinity == -Infinity
DiffInfinity == 1 - Infinity
RangeInfinity == 1 .. Infinity
DivInfinity == Infinity / 2
====
