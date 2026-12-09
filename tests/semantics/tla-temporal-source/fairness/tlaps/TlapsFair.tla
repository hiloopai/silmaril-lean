------------------------------- MODULE TlapsFair -------------------------------
(* Pinned TLAPS probe of FairHome under the diagonal map I(z). The replayed  *)
(* enabledness test of I(z)!Fair is TRUE and that of the pulled-back WF is   *)
(* FALSE, so I(z)!Fair is FALSE and WF_<<z, z>>(I(z)!Split) is TRUE. Each    *)
(* Wrong theorem is the opposite value and must stay unproved.               *)
EXTENDS TLAPS
VARIABLE z
I(a) == INSTANCE FairTests WITH x <- a, y <- a

THEOREM BoundEnabled == I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
THEOREM NotPulledEnabled == ~ENABLED <<I(z)!Split>>_<<z, z>>
  BY ExpandENABLED DEF I!Split
THEOREM WrongBoundEnabled == ~I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
THEOREM WrongPulledEnabled == ENABLED <<I(z)!Split>>_<<z, z>>
  BY ExpandENABLED DEF I!Split
THEOREM NotBound == ~I(z)!Fair
<1>1. I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
<1>2. ~<<I(z)!Split>>_<<z, z>>
  BY DEF I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!Fair, I!CanSplit
THEOREM Pulled == WF_<<z, z>>(I(z)!Split)
<1>1. ~ENABLED <<I(z)!Split>>_<<z, z>>
  BY ExpandENABLED DEF I!Split
<1>. QED
  BY <1>1, PTL
THEOREM WrongBound == I(z)!Fair
<1>1. I(z)!CanSplit
  BY ExpandENABLED DEF I!CanSplit, I!Split
<1>2. ~<<I(z)!Split>>_<<z, z>>
  BY DEF I!Split
<1>. QED
  BY <1>1, <1>2, PTL DEF I!Fair, I!CanSplit
================================================================================
