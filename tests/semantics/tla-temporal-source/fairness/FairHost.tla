------------------------------- MODULE FairHost -------------------------------
(* I(z) maps the host state onto the diagonal x = y = z of the home space,   *)
(* which is not surjective. J maps it onto every home state.                 *)
VARIABLES z, w

I(a) == INSTANCE FairHome WITH x <- a, y <- a
J == INSTANCE FairHome WITH x <- z, y <- w

Bound == I(z)!Fair
Pulled == WF_<<z, z>>(I(z)!Split)
BoundX == I(z)!FairX
Onto == J!Fair
OntoPulled == WF_<<z, w>>(J!Split)
================================================================================
