------------------------------ MODULE Guarantees ------------------------------
(* The guarantee operator, Specifying Systems sections 10.7 and 16.2.4.     *)
(* F -+-> G holds of a behavior iff F => G holds and, for every n, if the   *)
(* first n states extend to a behavior satisfying F, then the first n + 1   *)
(* states extend to a behavior satisfying G.                                *)
VARIABLES x, y

Env == [](y = TRUE)
Sys == [](x = TRUE)
Contract == Env -+-> Sys
Unicode == Env ⇸ Sys

Initial == (y = TRUE) -+-> (x = TRUE)
LeadsTo == (y = TRUE) ~> (x = TRUE)
Implication == Env => Sys

Vacuous == FALSE -+-> Sys
Valid == TRUE -+-> Sys
Nested == [](x = TRUE) /\ (Env -+-> Sys)
=============================================================================
