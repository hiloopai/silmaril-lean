---------------------------- MODULE HidingCaptured ----------------------------
(* Naive textual substitution of x <- h into NoDelay: the host's h is        *)
(* captured by the binder, so the result is illegal in the host (book p. 335). *)
VARIABLES h, z
Captured == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_h) => [](h = TRUE)
================================================================================
