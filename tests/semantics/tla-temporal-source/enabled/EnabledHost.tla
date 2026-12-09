------------------------------ MODULE EnabledHost ------------------------------
(* I(z) maps the host state onto the diagonal x = y = z of the home space,   *)
(* which is not surjective. J maps it onto every home state.                 *)
VARIABLES z, w

I(a) == INSTANCE EnabledHome WITH x <- a, y <- a
J == INSTANCE EnabledHome WITH x <- z, y <- w

Bound == I(z)!CanSplit
Pulled == ENABLED I(z)!Split
Swapped == I(z)!CanSwap
SwapPulled == ENABLED I(z)!Swap
Guarded == I(z)!Guard
Onto == J!CanSplit
OntoPulled == ENABLED J!Split
NestedBound == I(z)!Nested
================================================================================
