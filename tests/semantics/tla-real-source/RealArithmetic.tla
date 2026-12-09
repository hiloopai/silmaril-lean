---- MODULE RealArithmetic ----
EXTENDS Reals
Sum == 1.5 + 2.25 = 3.75
MixedSum == 0.5 + 1 = 1.5
IntegralSum == 0.5 + 0.5
Difference == 1 - 0.25 = 0.75
Negation == -0.5 = 0 - 0.5
Product == 0.5 * 0.5 = 0.25
MixedProduct == 3 * 0.5
IntegerArithmetic == 2 + 3 * 4 - 1
Less == 0.5 < 1
NotLess == 1.5 < 1.50
LessEq == 1.5 \leq 1.50
Greater == 2 > 1.99
GreaterEq == 0.1 \geq 0.2
MixedNegative == -1 < -0.5
SumInInt == 0.5 + 0.5 \in Int
BadSum == TRUE + 0.5
BadNegation == -{}
BadOrder == {} \leq 0.5
SameNonreal == {} \leq {}
RealPower == 0.5 ^ 2
FractionalInterval == 0.5 .. 2
PowerEquation == 1.5 ^ 3 = 3.375
IntegralPower == 0.5 ^ 2 * 4
IntegerPower == 2 ^ 10
DecimalBase == 2.0 ^ 3
DecimalExponent == 0.5 ^ 2.0 = 0.25
ZeroExponent == 0.5 ^ 0
ZeroBase == 0.0 ^ 3
ZeroZero == 0.0 ^ 0
NegativeExponent == 0.5 ^ (-1)
FractionalExponent == 4 ^ 0.5
ZeroFractional == 0 ^ 0.5
BadPower == TRUE ^ 2
NegativeBase == (-0.5) ^ 3 = -0.125
FractionalReciprocal == 2.5 ^ (-2) = 0.16
NegativeBaseReciprocal == (-2) ^ (-3) = -0.125
IntegralReciprocal == (-0.5) ^ (-3)
ZeroNegative == 0.0 ^ (-2)
NegativeFractional == 4 ^ (-0.5)
IntegerReciprocal == 2 ^ (-1)
PositiveInterval == 0.5 .. 2.5 = 1 .. 2
NegativeInterval == -1.5 .. 0.5 = -1 .. 0
EmptyFractional == 0.25 .. 0.75 = {}
EmptyReversed == 2 .. 1.5 = {}
IntervalMember == 1 \in 0.5 .. 1.5
NonintegerMember == 0.5 \in 0 .. 1.5
IntegralBounds == 1.0 .. 3.0 = 1 .. 3
BadIntervalLeft == TRUE .. 2.5
BadIntervalRight == 0.5 .. {}
====
