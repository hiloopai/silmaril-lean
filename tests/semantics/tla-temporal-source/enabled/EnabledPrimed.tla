---- MODULE EnabledPrimed ----
VARIABLE z
I(a) == INSTANCE EnabledHome WITH x <- a, y <- a
Bad == I(z')!Peek
====
