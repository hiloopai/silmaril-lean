---- MODULE CompositionTemporal ----
VARIABLE x
Bad == ([](x = TRUE)) \cdot (x' = x)
====
