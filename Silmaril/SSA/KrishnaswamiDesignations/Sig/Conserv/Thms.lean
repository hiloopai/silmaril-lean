module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Conserv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.Conserv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Conserv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- The collapse of a pure erased term is pure. -/
theorem Pure.collapse {u : ETm 𝒩 Γ L P} (h : u.Pure) : u.collapse.Pure :=
  Pure.proof_collapse h

end ETm

/-- **The collapse of an erased equation is an equation of λ_lab, if the collapse of each axiom
is.** -/
theorem EEqv.collapse {𝒩 : S.ThrDes}
    {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, Ax e e' →
      LEqv e.collapse e'.collapse)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : ETm 𝒩 Γ L P} (h : EEqv Ax u u') :
    LEqv u.collapse u'.collapse :=
  EEqv.proof_collapse hA h

/-- **The equality of erased terms with no axiom is conservative over the equality of λ_lab.** -/
theorem LEqv.of_toE {𝒩 : S.ThrDes} {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : EEqv (fun {_ _} (_ _ : ETm 𝒩 _ _ .reg) => False) (u.toDesignated 𝒩)
      (u'.toDesignated 𝒩)) : LEqv u u' := by
  simpa only [ETm.collapse_toE] using EEqv.collapse (fun hax => hax.elim) h

/-- With no axiom, two terms of λ_lab are equal as erased terms exactly if they are equal in
`LEqv`. -/
theorem LEqv.toE_iff {𝒩 : S.ThrDes} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    {u u' : LTm S Γ L P} :
    EEqv (fun {_ _} (_ _ : ETm 𝒩 _ _ .reg) => False) (u.toDesignated 𝒩) (u'.toDesignated 𝒩) ↔
      LEqv u u' :=
  ⟨LEqv.of_toE, LEqv.toE _⟩

end SSA.Designated
