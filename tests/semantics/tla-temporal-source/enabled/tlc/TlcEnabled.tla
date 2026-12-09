------------------------------ MODULE TlcEnabled ------------------------------
(* Pinned TLC probe of EnabledHome. By the rule of Specifying Systems       *)
(* section 17.8, I(z)!CanSplit, I(z)!CanSwap and J!CanSplit are TRUE, and   *)
(* I(z)!Guard, ENABLED I(z)!Split and ENABLED I(z)!Swap are FALSE.          *)
VARIABLES z, w
I(a) == INSTANCE EnabledHome WITH x <- a, y <- a
J == INSTANCE EnabledHome WITH x <- z, y <- w
Init == z \in BOOLEAN /\ w \in BOOLEAN
Next == UNCHANGED <<z, w>>
Bound == I(z)!CanSplit
Pulled == ENABLED I(z)!Split
Swapped == I(z)!CanSwap
SwapPulled == ENABLED I(z)!Swap
Guarded == I(z)!Guard
Onto == J!CanSplit
OntoPulled == ENABLED J!Split
Nested == I(z)!Nested
Reference == /\ Bound /\ ~Pulled /\ Swapped /\ ~SwapPulled /\ ~Guarded
             /\ Onto /\ OntoPulled /\ Nested
================================================================================
