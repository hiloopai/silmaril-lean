---- MODULE CompositionPrimed ----
VARIABLE x
Bad == ((x' = TRUE) \cdot (x' = x))'
====
