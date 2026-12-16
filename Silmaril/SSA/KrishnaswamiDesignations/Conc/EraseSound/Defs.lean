module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ToLabEqv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseLab.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseLayers.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- The axioms of an erased equality are equations of λ_lab between the translations. -/
def _root_.SSA.Designated.SC.AxLab
    (AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg → ETm 𝒩 Γ L .reg → Prop) : Prop :=
  ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm 𝒩 Γ L .reg}, AxE e e' → LEqv e.toLab e'.toLab

/-- With no axiom there is nothing to ask. -/
theorem _root_.SSA.Designated.SC.AxLab.none : AxLab (𝒩 := 𝒩) (fun _ _ => False) := fun h => h.elim

section Trees

variable {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg →
  ETm 𝒩 Γ L .reg → Prop} {Γ : Ctx S} {l : S.LTy} {P : S.CTy}

/-- **(B3c)**: two erased terms that are equal in the erased equality have the same tree. -/
theorem _root_.SSA.Designated.EEqv.den_eq (hAx : AxLab AxE) {e e' : ETm 𝒩 Γ l P}
    (h : EEqv AxE e e') : e.den T = e'.den T :=
  ETm.den_eq_of_toLab (EEqv.toLab hAx h)

/-- The same, with no axiom. -/
theorem _root_.SSA.Designated.EEqv.den_eq_noAx {e e' : ETm 𝒩 Γ l P}
    (h : EEqv (fun _ _ => False) e e') : e.den T = e'.den T :=
  EEqv.den_eq AxLab.none h

/-- **Soundness of the equality of λ_lab for the trees of the calculus**: two terms of λ_lab that
are equal in `LEqv` have the same tree. -/
theorem _root_.SSA.Designated.LEqv.den_toE_eq {u u' : LTm S Γ l P} (h : LEqv u u') :
    (u.toDesignated 𝒩).den T = (u'.toDesignated 𝒩).den T :=
  EEqv.den_eq_noAx (LEqv.toE _ h)

end Trees

end Ref

end SSA.Designated
