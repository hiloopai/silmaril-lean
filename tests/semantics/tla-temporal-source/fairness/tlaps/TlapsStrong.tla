------------------------------ MODULE TlapsStrong ------------------------------
(* Pinned TLAPS probe of StrongHome under the diagonal map I(z). The replayed *)
(* test of I(z)!Strong is TRUE, so I(z)!Strong is FALSE, while SF of the     *)
(* pullback is TRUE. The replayed test of I(z)!Guarded is z = TRUE and its   *)
(* steps never occur, so the replayed WF and SF of Guarded hold exactly when *)
(* z is infinitely often, respectively eventually always, not TRUE. Each     *)
(* Wrong theorem is an opposite value and must stay unproved.                *)
EXTENDS TLAPS
VARIABLE z
I(a) == INSTANCE StrongTests WITH x <- a, y <- a

THEOREM NotBound == ~I(z)!Strong
<1>1. I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
<1>2. ~<<I(z)!Split>>_<<z, z>>
  BY DEF I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!Strong, I!CanSplit
THEOREM Pulled == SF_<<z, z>>(I(z)!Split)
<1>1. ~ENABLED <<I(z)!Split>>_<<z, z>>
  BY ExpandENABLED DEF I!Split
<1>. QED
  BY <1>1, PTL
THEOREM WrongBound == I(z)!Strong
<1>1. I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
<1>2. ~<<I(z)!Split>>_<<z, z>>
  BY DEF I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!Strong, I!CanSplit
THEOREM GuardedEnabled == I(z)!CanGuarded <=> z = TRUE
  BY ExpandENABLED DEF I!CanGuarded, I!Guarded, I!Split
THEOREM WrongGuardedEnabled == I(z)!CanGuarded
  BY ExpandENABLED DEF I!CanGuarded, I!Guarded, I!Split
THEOREM StrongGuarded == I(z)!StrongGuarded <=> <>[]~(z = TRUE)
<1>1. I(z)!CanGuarded <=> z = TRUE
  BY ExpandENABLED DEF I!CanGuarded, I!Guarded, I!Split
<1>2. ~<<I(z)!Guarded>>_<<z, z>>
  BY DEF I!Guarded, I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!StrongGuarded, I!CanGuarded
THEOREM WeakGuarded == I(z)!WeakGuarded <=> []<>~(z = TRUE)
<1>1. I(z)!CanGuarded <=> z = TRUE
  BY ExpandENABLED DEF I!CanGuarded, I!Guarded, I!Split
<1>2. ~<<I(z)!Guarded>>_<<z, z>>
  BY DEF I!Guarded, I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!WeakGuarded, I!CanGuarded
THEOREM Separation == []<>(z = TRUE) /\ []<>~(z = TRUE) =>
                        I(z)!WeakGuarded /\ ~I(z)!StrongGuarded
<1>1. I(z)!CanGuarded <=> z = TRUE
  BY ExpandENABLED DEF I!CanGuarded, I!Guarded, I!Split
<1>2. ~<<I(z)!Guarded>>_<<z, z>>
  BY DEF I!Guarded, I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!StrongGuarded, I!WeakGuarded, I!CanGuarded
THEOREM WrongWeakStrong == I(z)!WeakGuarded => I(z)!StrongGuarded
<1>1. I(z)!CanGuarded <=> z = TRUE
  BY ExpandENABLED DEF I!CanGuarded, I!Guarded, I!Split
<1>2. ~<<I(z)!Guarded>>_<<z, z>>
  BY DEF I!Guarded, I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!StrongGuarded, I!WeakGuarded, I!CanGuarded
================================================================================
