---- MODULE TlcComposition ----
VARIABLES x, y
Init == x = FALSE /\ y = FALSE
Next == (x' = TRUE /\ y' = y) \cdot (y' = x /\ x' = x)
====
