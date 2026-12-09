------------------------------ MODULE HidingHost ------------------------------
(* The host declares its own h, spelled like the home binder of NoDelay:     *)
(* replay must rename the binder apart from the substituted x <- h.          *)
(* Distributed quantifies the instantiated Body on the host side.            *)
VARIABLES h, z

I == INSTANCE HidingHome WITH x <- h, b <- z
K(k) == INSTANCE HidingHome WITH x <- h, b <- k

Bound == I!NoDelay
Distributed == \AA k : K(k)!Body
================================================================================
