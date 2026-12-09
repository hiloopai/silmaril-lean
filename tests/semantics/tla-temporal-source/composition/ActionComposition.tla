------------------------- MODULE ActionComposition -------------------------
(* Action composition, Specifying Systems section 16.2.3:                *)
(* s -(A \cdot B)-> t holds iff A(s, m) and B(m, t) for one state m.     *)
VARIABLES x, y

Set == x' = TRUE
Copy == y' = x /\ x' = x
Chain == Set \cdot Copy
Unicode == Set ⋅ Copy

Left == x' = TRUE
Right == x = FALSE /\ y' = TRUE
Mismatch == Left \cdot Right

Unframed == Set \cdot (y' = y)
Constant == TRUE \cdot TRUE
CanChain == ENABLED (Set \cdot Copy)
Spec == (x = FALSE) /\ [][Set \cdot Copy]_<<x, y>>
=============================================================================
