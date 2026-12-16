module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETm.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.ETm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/ETm.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

namespace ETm

variable {S : Sig} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- An erased term that is a term of λ_lab is that term. -/
theorem toL_eq_some {e : ETm 𝒩 Γ L P} {u : LTm S Γ L P} (h : e.toL = some u) :
    e = u.toDesignated 𝒩 :=
  proof_toL_eq_some h

end ETm

end SSA.Designated
