------------------------------ MODULE EnabledHome ------------------------------
(* Home module for INSTANCE replay of ENABLED (Specifying Systems section    *)
(* 17.8, p. 335): the primed variables of A in ENABLED A are bound, so      *)
(* instantiation renames them before substituting the unprimed ones.        *)
VARIABLES x, y

Split == x' = TRUE /\ y' = FALSE
CanSplit == ENABLED Split
Swap == x' = y /\ y' = ~x
CanSwap == ENABLED Swap
Guard == ENABLED (x /= y /\ x' = x)
Peek == ENABLED (x = TRUE)
Nested == ENABLED (Split /\ CanSplit)
================================================================================
