---- MODULE CompositionHost ----
VARIABLE x
I == INSTANCE CompositionInner WITH v <- x
Replayed == I!Step
====
