------------------------------ MODULE TlapsEnabled -----------------------------
(* Pinned TLAPS probe of EnabledHome under the diagonal map I(z). The        *)
(* Positive theorems are the reference values of Specifying Systems section  *)
(* 17.8; each Wrong theorem is the opposite value and must stay unproved.    *)
EXTENDS TLAPS
VARIABLE z
I(a) == INSTANCE EnabledHome WITH x <- a, y <- a

THEOREM Bound == I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
THEOREM NotPulled == ~ENABLED I(z)!Split
  BY ExpandENABLED DEF I!Split
THEOREM Swapped == I(z)!CanSwap
  BY ExpandENABLED DEF I!CanSwap, I!Swap
THEOREM NotSwapPulled == ~ENABLED I(z)!Swap
  BY ExpandENABLED DEF I!Swap
THEOREM NotGuarded == ~I(z)!Guard
  BY ExpandENABLED DEF I!Guard
THEOREM WrongBound == ~I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
THEOREM WrongPulled == ENABLED I(z)!Split
  BY ExpandENABLED DEF I!Split
================================================================================
