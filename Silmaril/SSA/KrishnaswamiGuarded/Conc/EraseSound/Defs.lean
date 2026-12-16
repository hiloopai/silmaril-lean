module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EraseLab.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EraseLayers.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseSound.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- The axioms of an erased equality are equations of λ_lab between the translations. -/
def _root_.SSA.Guarded.SC.AxLab (T : ThrModel I.toInterpretation)
    (AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S T.tid T.lck Γ L .reg → ETm S T.tid T.lck Γ L .reg →
      Prop) : Prop :=
  ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S T.tid T.lck Γ L .reg}, AxE e e' →
    LEqv e.toLab e'.toLab

/-- With no axiom there is nothing to ask. -/
theorem _root_.SSA.Guarded.SC.AxLab.none : AxLab T (fun _ _ => False) := fun h => h.elim

section Trees

variable {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S T.tid T.lck Γ L .reg →
  ETm S T.tid T.lck Γ L .reg → Prop} {Γ : Ctx S} {l : S.LTy} {P : S.CTy}

/-- **(B3c)**: two erased terms that are equal in the erased equality have the same tree. -/
theorem _root_.SSA.Guarded.EEqv.den_eq (hAx : AxLab T AxE) {e e' : ETm S T.tid T.lck Γ l P}
    (h : EEqv AxE e e') : ETm.den T e = ETm.den T e' :=
  ETm.den_eq_of_toLab (EEqv.toLab hAx h)

/-- The same, with no axiom. -/
theorem _root_.SSA.Guarded.EEqv.den_eq_noAx {e e' : ETm S T.tid T.lck Γ l P}
    (h : EEqv (fun _ _ => False) e e') : ETm.den T e = ETm.den T e' :=
  EEqv.den_eq AxLab.none h

/-- **Soundness of the equality of λ_lab for the trees of the calculus**: two terms of λ_lab that
are equal in `LEqv` have the same tree. -/
theorem _root_.SSA.Guarded.LEqv.den_toE_eq {u u' : LTm S Γ l P} (h : LEqv u u') :
    ETm.den T (u.toE T.tid T.lck) = ETm.den T (u'.toE T.tid T.lck) :=
  EEqv.den_eq_noAx (LEqv.toE _ h)

end Trees

end Ref

end SSA.Guarded
