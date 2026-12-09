------------------------------- MODULE FairHome -------------------------------
(* Home module for INSTANCE replay of WF (Specifying Systems sections       *)
(* 16.2.4 and 17.8). WF_e(A) is []<>~ENABLED <<A>>_e \/ []<><<A>>_e, and    *)
(* instantiation distributes over every operator of it except ENABLED.     *)
VARIABLES x, y
Split == x' = TRUE /\ y' = FALSE
Fair == WF_<<x, y>>(Split)
FairX == WF_x(Split)
================================================================================
