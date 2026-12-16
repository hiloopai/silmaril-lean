module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.AddOps.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSig.Thms

/-!
# Neel Krishnaswami’s thread signature

In `ssa-v2` at `1e57f9a6d08ccf249e943f48566cb0243248574f`,
`lean/SSA/Sig/ThrSig.lean` uses `Sig.addOps` throughout. The earlier
lifts over `Sig.ext` already have these types by reduction.
-/

namespace SSA.Sig

/-- Silmaril compatibility equation for the two presentations of extended signatures. -/
public theorem ext_eq_addOps (S : Sig) (K : Type) (src trg : K → S.Ty) :
    S.ext K src trg = S.addOps K src trg := rfl

end SSA.Sig
