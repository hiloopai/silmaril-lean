---------------------------- MODULE FairStrongHost ----------------------------
VARIABLE z
I(a) == INSTANCE FairStrong WITH x <- a, y <- a
Bound == I(z)!Strong
================================================================================
