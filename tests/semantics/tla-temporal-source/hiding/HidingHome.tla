------------------------------ MODULE HidingHome ------------------------------
(* Home module for INSTANCE replay of \AA (Specifying Systems sections 16.2.4 *)
(* and 17.8). \AA h : F is ~\EE h : ~F, and instantiation distributes over   *)
(* both: h is an explicit binder, so substitution only renames it apart.     *)
(* In NoDelay, a hidden h that starts FALSE may license a change of x only   *)
(* on a step where h falls from TRUE to FALSE. Body is the same formula with *)
(* the hidden variable declared as b, for the host to quantify itself.       *)
VARIABLES x, b
NoDelay == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_x) => [](x = TRUE)
Body == (b = FALSE /\ [][b = TRUE /\ b' = FALSE]_x) => [](x = TRUE)
================================================================================
