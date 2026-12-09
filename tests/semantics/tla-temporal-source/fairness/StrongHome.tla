------------------------------ MODULE StrongHome ------------------------------
(* Home module for INSTANCE replay of SF (Specifying Systems sections 16.2.4 *)
(* and 17.8). SF_e(A) is <>[]~ENABLED <<A>>_e \/ []<><<A>>_e, and            *)
(* instantiation distributes over every operator of it except ENABLED.      *)
(* Guarded is enabled at a home state exactly when x is TRUE.               *)
VARIABLES x, y
Split == x' = TRUE /\ y' = FALSE
Guarded == x = TRUE /\ Split
Strong == SF_<<x, y>>(Split)
StrongGuarded == SF_<<x, y>>(Guarded)
WeakGuarded == WF_<<x, y>>(Guarded)
================================================================================
