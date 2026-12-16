module

public import Silmaril.SSA.Krishnaswami599.Sig.Conserv.Defs
import Silmaril.Proofs.SSA.Krishnaswami599.Sig.Conserv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Conserv.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- The collapse of a pure erased term is pure. -/
theorem Pure.collapse {u : ETm S tid lck Γ L P} (h : u.Pure) : u.collapse.Pure :=
  Pure.proof_collapse h

end ETm

/-- **The collapse of an erased equation is an equation of λ_lab, if the collapse of each axiom
is.** -/
theorem EEqv.collapse {tid lck : S.Base}
    {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ L .reg}, Ax e e' →
      LEqv e.collapse e'.collapse)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : ETm S tid lck Γ L P} (h : EEqv Ax u u') :
    LEqv u.collapse u'.collapse :=
  EEqv.proof_collapse hA h

/-- **The equality of erased terms with no axiom is conservative over the equality of λ_lab.** -/
theorem LEqv.of_toE {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : EEqv (fun {_ _} (_ _ : ETm S tid lck _ _ .reg) => False) (u.toE tid lck)
      (u'.toE tid lck)) : LEqv u u' := by
  simpa only [ETm.collapse_toE] using EEqv.collapse (fun hax => hax.elim) h

/-- With no axiom, two terms of λ_lab are equal as erased terms exactly if they are equal in
`LEqv`. -/
theorem LEqv.toE_iff {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    {u u' : LTm S Γ L P} :
    EEqv (fun {_ _} (_ _ : ETm S tid lck _ _ .reg) => False) (u.toE tid lck) (u'.toE tid lck) ↔
      LEqv u u' :=
  ⟨LEqv.of_toE, LEqv.toE _⟩

end SSA
