------------------------------ MODULE FairStrong ------------------------------
(* SF under INSTANCE replay needs its own opt-in, not the WF one.             *)
VARIABLES x, y
Strong == SF_<<x, y>>(x' = TRUE /\ y' = FALSE)
================================================================================
