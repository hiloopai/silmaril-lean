module

public import Silmaril.SSA.SignatureTransport.Fields.Thms

/-!
# Detecting reflection of grade predicates at an arrow

New Silmaril proofs on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.SignatureTransport

namespace Jump

open SSA.Ref (CRuleD16)

/-- Only stoup and application, and only at the typing flag. -/
def rules (b : Bool) : CRuleD16 → Prop
  | .stoup => b = false
  | .app => b = false
  | _ => False

end Jump
end SSA.SignatureTransport
