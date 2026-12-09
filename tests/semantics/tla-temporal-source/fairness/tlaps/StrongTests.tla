------------------------------ MODULE StrongTests ------------------------------
(* The enabledness tests of StrongHome's fairness formulas, for the TLAPS    *)
(* probe.                                                                    *)
EXTENDS StrongHome
CanSplit == ENABLED <<Split>>_<<x, y>>
CanGuarded == ENABLED <<Guarded>>_<<x, y>>
================================================================================
