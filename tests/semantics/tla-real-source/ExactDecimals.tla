---- MODULE ExactDecimals ----
EXTENDS Reals
One == 1.0 = 1
Quarter == 1.25 = 5 / 4
TrailingZero == 1.10 = 1.1
LeadingZero == 1.05 = 1.5
Unequal == 1.25 = 1
Thousandth == 0.001 = 1 / 1000
ExactQuotient == 6 / 3 = 2
IntegralDecimal == 1.0 \div 1
FractionalDividend == 2.5 \div 2
ZeroDivisor == 1 / 0
BadDividend == TRUE / 2
InReal == 1.25 \in Real
NotInInt == 1.25 \in Int
IntInReal == 7 \in Real
UsesInfinity == Infinity
====
