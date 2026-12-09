------------------------------ MODULE StrongHost ------------------------------
(* I(z) maps the host state onto the diagonal x = y = z of the home space,   *)
(* which is not surjective. J maps it onto every home state.                 *)
VARIABLES z, w

I(a) == INSTANCE StrongHome WITH x <- a, y <- a
J == INSTANCE StrongHome WITH x <- z, y <- w

Bound == I(z)!Strong
Pulled == SF_<<z, z>>(I(z)!Split)
StrongGuarded == I(z)!StrongGuarded
WeakGuarded == I(z)!WeakGuarded
GuardedPulled == SF_<<z, z>>(I(z)!Guarded)
Onto == J!Strong
OntoPulled == SF_<<z, w>>(J!Split)
================================================================================
