--------------------------- MODULE CapturedReading ---------------------------
(* The captured text of HidingCaptured in a module without its own h: every  *)
(* occurrence of h is the hidden one, so it no longer reads a host variable. *)
VARIABLE z
Captured == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_h) => [](h = TRUE)
================================================================================
