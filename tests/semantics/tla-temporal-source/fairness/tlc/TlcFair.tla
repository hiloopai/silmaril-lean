-------------------------------- MODULE TlcFair --------------------------------
(* Pinned TLC probe of FairHome. By Specifying Systems sections 16.2.4 and   *)
(* 17.8, I(z)!Fair holds on no behavior, WF_<<z, z>>(I(z)!Split) on every    *)
(* behavior, I(z)!FairX exactly when z is infinitely often TRUE, and J!Fair  *)
(* exactly when WF_<<z, w>>(J!Split) does. Next allows every step.          *)
VARIABLES z, w
I(a) == INSTANCE FairHome WITH x <- a, y <- a
J == INSTANCE FairHome WITH x <- z, y <- w
Init == z \in BOOLEAN /\ w \in BOOLEAN
Next == z' \in BOOLEAN /\ w' \in BOOLEAN
Spec == Init /\ [][Next]_<<z, w>>
Bound == I(z)!Fair
Pulled == WF_<<z, z>>(I(z)!Split)
BoundX == I(z)!FairX
Onto == J!Fair
OntoPulled == WF_<<z, w>>(J!Split)
NotBound == ~Bound
XOften == BoundX => []<>(z = TRUE)
OftenX == []<>(z = TRUE) => BoundX
OntoAgrees == Onto => OntoPulled
PulledAgrees == OntoPulled => Onto
================================================================================
