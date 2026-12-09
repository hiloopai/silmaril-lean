---- MODULE CompositionUnchanged ----
VARIABLE x
Bad == UNCHANGED ((x' = TRUE) \cdot (x' = x))
====
