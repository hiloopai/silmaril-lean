---- MODULE IntegerArithmetic ----
EXTENDS Integers
VARIABLES a, d
Quotient == (-(2^3)) \div 3
Remainder == (-8) % 3
SmallNegativeQuotient == (-1) \div 3
NegativeBase == (-2)^3
ZeroExponent == (-2)^0
Guarded == IF d > 0 THEN a \div d ELSE 99
ZeroDivisor == 8 \div 0
NegativeDivisor == 8 \div (-3)
ZeroModulus == 8 % 0
NegativeModulus == 8 % (-3)
BadDividend == TRUE \div 3
BadModulus == 8 % FALSE
BadExponent == 2^TRUE
NegativeExponent == 2^(-1)
ZeroPowerZero == 0^0
PrefixPrecedence == -(2^3) \div 3
Product == (-2) * 3
====
