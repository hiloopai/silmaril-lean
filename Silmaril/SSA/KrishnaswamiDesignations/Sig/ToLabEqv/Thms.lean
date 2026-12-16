module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLabEqv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ToLabSubst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.ToLabEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ToLabEqv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig} {𝒩 : S.ThrDes}

local notation "S⁺" => 𝒩.withThr

/-- **(B3b)**: the erased equality, read through the translation, is the equality of λ_lab. -/
theorem EEqv.toLab
    {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
    (hAx : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, Ax e e' →
      LEqv e.toLab e'.toLab)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {e e' : ETm 𝒩 Γ L P} (h : EEqv Ax e e') :
    LEqv e.toLab e'.toLab :=
  EEqv.proof_toLab hAx h

/-- The erased equality with no axiom is the equality of λ_lab, read through the translation. -/
theorem EEqv.toLab_noAx {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {e e' : ETm 𝒩 Γ L P}
    (h : EEqv (fun _ _ => False) e e') : LEqv e.toLab e'.toLab :=
  EEqv.toLab (fun h => h.elim) h

end SSA.Designated
