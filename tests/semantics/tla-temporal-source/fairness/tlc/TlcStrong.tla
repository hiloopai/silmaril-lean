------------------------------- MODULE TlcStrong -------------------------------
(* Pinned TLC probe of StrongHome. By Specifying Systems sections 16.2.4 and *)
(* 17.8, I(z)!Strong holds on no behavior and SF_<<z, z>>(I(z)!Split) on     *)
(* every behavior. I(z)!Guarded is enabled exactly when z is TRUE and never  *)
(* taken, so I(z)!StrongGuarded holds exactly when z is eventually always    *)
(* FALSE and I(z)!WeakGuarded exactly when z is infinitely often FALSE: a    *)
(* behavior alternating z separates them. Next allows every step.           *)
VARIABLES z, w
I(a) == INSTANCE StrongHome WITH x <- a, y <- a
J == INSTANCE StrongHome WITH x <- z, y <- w
Init == z \in BOOLEAN /\ w \in BOOLEAN
Next == z' \in BOOLEAN /\ w' \in BOOLEAN
Spec == Init /\ [][Next]_<<z, w>>
Bound == I(z)!Strong
Pulled == SF_<<z, z>>(I(z)!Split)
StrongGuarded == I(z)!StrongGuarded
WeakGuarded == I(z)!WeakGuarded
GuardedPulled == SF_<<z, z>>(I(z)!Guarded)
Onto == J!Strong
OntoPulled == SF_<<z, w>>(J!Split)
NotBound == ~Bound
StrongStable == StrongGuarded => <>[](z = FALSE)
StableStrong == <>[](z = FALSE) => StrongGuarded
WeakOften == WeakGuarded => []<>(z = FALSE)
OftenWeak == []<>(z = FALSE) => WeakGuarded
StrongWeak == StrongGuarded => WeakGuarded
WeakStrong == WeakGuarded => StrongGuarded
OntoAgrees == Onto => OntoPulled
PulledAgrees == OntoPulled => Onto
================================================================================
