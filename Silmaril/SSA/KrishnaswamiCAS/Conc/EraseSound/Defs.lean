module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseLab.Thms
public import Silmaril.SSA.Krishnaswami599.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLabEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseSound.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# Soundness of the erased equality for trees, from the soundness of λ_lab
(notes/concurrent/bridge.md 2.3, (B3c); equations.md 4.16, (R1′))

Nothing of the proof of soundness of λ_lab is done again here: an erased term is translated to a
term of λ_lab over the signature with the thread operations (`ETm.toLab`), the erased equality is
the equality of λ_lab read through the translation (`EEqv.toLab`), the equality of λ_lab is sound
in every indexed Elgot Freyd category (`Interp.sound_lab`), and the tree of an erased term is its
semantics in the one of thread trees (`ETm.den_toLab`).

* `EEqv.den_eq`: **(B3c)**.  Two erased terms equal in the erased equality have the same tree, if
  each axiom is an equation of λ_lab between the translations.  `EEqv.den_eq_noAx`: with no axiom.
  No typing, and nothing is asked of the model.
* `LEqv.den_toE_eq`: two terms of λ_lab equal in `LEqv` have the same tree: ((S8)) at simple
  types, for every rule of λ_lab.
* `CCtx.er_plug_eeqv`: the erased equality is a congruence for the contexts of the calculus.
* `CCtxDer.out_eq_of_er_eeqv`, `CCtxDer.out_eq_of_er_eeqv_any`, `CtxEqAt.of_er_eeqv`:
  **(R1′) for the rules of λ_lab and the congruences of the thread formers.**  Two valid regions
  whose erasures are equal in the erased equality are equal by the contexts of the calculus.

Not here: the laws of `flip`.  They are false for trees.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The axioms of an erased equality are equations of λ_lab between the translations. -/
def AxLab (T : ThrModelD16 I)
    (AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S T.tid T.lck Γ L .reg → ETm S T.tid T.lck Γ L .reg →
      Prop) : Prop :=
  ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S T.tid T.lck Γ L .reg}, AxE e e' →
    LEqv e.toLab e'.toLab

/-- With no axiom there is nothing to ask. -/
theorem AxLab.none : AxLab T (fun _ _ => False) := fun h => h.elim

section Trees

variable {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S T.tid T.lck Γ L .reg →
  ETm S T.tid T.lck Γ L .reg → Prop} {Γ : Ctx S} {l : S.LTy} {P : S.CTy}

/-- **(B3c)**: two erased terms that are equal in the erased equality have the same tree. -/
theorem _root_.SSA.EEqv.den_eq (hAx : AxLab T AxE) {e e' : ETm S T.tid T.lck Γ l P}
    (h : EEqv AxE e e') : e.den T = e'.den T :=
  ETm.den_eq_of_toLab (EEqv.toLab hAx h)

/-- The same, with no axiom. -/
theorem _root_.SSA.EEqv.den_eq_noAx {e e' : ETm S T.tid T.lck Γ l P}
    (h : EEqv (fun _ _ => False) e e') : e.den T = e'.den T :=
  EEqv.den_eq AxLab.none h

/-- **Soundness of the equality of λ_lab for the trees of the calculus**: two terms of λ_lab that
are equal in `LEqv` have the same tree. -/
theorem _root_.SSA.LEqv.den_toE_eq {u u' : LTm S Γ l P} (h : LEqv u u') :
    (u.toE T.tid T.lck).den T = (u'.toE T.tid T.lck).den T :=
  EEqv.den_eq_noAx (LEqv.toE _ h)

end Trees

end Ref

end SSA
