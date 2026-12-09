------------------------------ MODULE TlcHiding ------------------------------
(* Pinned TLC on a replayed \AA: a spec allowing every step, with Bound as a *)
(* temporal property. TLC has no case for temporal quantification.          *)
VARIABLES h, z
I == INSTANCE HidingHome WITH x <- h, b <- z
Spec == h \in BOOLEAN /\ z \in BOOLEAN /\ [][h' \in BOOLEAN /\ z' \in BOOLEAN]_<<h, z>>
Bound == I!NoDelay
================================================================================
