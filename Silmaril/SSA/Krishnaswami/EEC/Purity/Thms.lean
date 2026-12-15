module

public import Silmaril.SSA.Krishnaswami.EEC.Purity.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.Purity

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Purity.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace EEC

namespace Interp

open Model (Pres)

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-- The fundamental lemma, returner side: the denotation of a pure computation sends value-like
elements of its stoup to value-like elements of its type. -/
theorem pres_interpD : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} → (t : Cmp S Γ Δ Q) →
    t.isPure = true → Pres (I.stpCodeD Δ) (I.codeD Q) (I.interpC t) :=
  @proof_pres_interpD V _ _ _ S M I

/-- At a returner type, the value-like elements are the coevaluations of values. -/
theorem good_ret : (R : RTy S.Base) → (I.ret R).Good (I.codeD R.toC)
  | .ret _ => Model.Copow.Good.free _ _
  | .oplus R R' => (good_ret R).sum (good_ret R')
  | .empty => Model.Copow.Good.zero _

/-- Returner side: a pure computation between returner types has a pure Kleisli form. -/
theorem toK_pure_ret {Γ : Ctx S} {S₁ S₁' : RTy S.Base} (h : Cmp S Γ (some S₁.toC) S₁'.toC)
    (hh : h.isPure = true) :
    ∃ w, Model.toK (I.ret S₁) (I.ret S₁') (I.interpC h) = M.Kd.pure w :=
  Model.toK_pure_of_pres (I.good_ret S₁) (I.good_ret S₁') (I.pres_interpD h hh)

/-- The fundamental lemma, label side: the denotation of a pure computation, read as a map of
the dual model from its type to its stoup, preserves the predicate of the dual model. -/
theorem pres_interpL : {Γ : Ctx S} → {Δ : Stoup S} → {Q : CTy S.Base} → (t : Cmp S Γ Δ Q) →
    t.isPure = true → Pres (N := M.toModel.dual) (I.codeL Q) (I.stpCodeL Δ) (I.interpC t) :=
  @proof_pres_interpL V _ _ _ S M I

/-- At a label type, the value-like elements of the dual model are the coevaluations of values
(in the model: the evaluations at a value). -/
theorem good_lab : (L : LTy S.Base) →
    Model.Copow.Good (N := M.toModel.dual) (I.lab L) (I.codeL L.toC)
  | .arr _ => Model.Copow.Good.free _ _
  | .with_ L L' => (good_lab L).sum (good_lab L')
  | .top => Model.Copow.Good.zero _

/-- Label side: a pure computation between label types has a pure Kleisli form in the dual
model. -/
theorem toK_pure_lab {Γ : Ctx S} {L' L : LTy S.Base} (h : Cmp S Γ (some L'.toC) L.toC)
    (hh : h.isPure = true) :
    ∃ w, Model.toK (M := M.toModel.dual) (I.lab L) (I.lab L') (I.interpC h) = M.Kl.pure w :=
  Model.toK_pure_of_pres (N := M.toModel.dual) (I.good_lab L) (I.good_lab L')
    (I.pres_interpL h hh)

/-! ## Soundness without proviso -/

/-- Every Elgot model validates the side condition of the notes: a syntactically pure term
between returner types, or between label types, denotes a map with a pure Kleisli form
(proofs.md §8.12; §10 used to list this as not proved). -/
theorem validates_pure : I.Validates Side.pure where
  ret h hh := I.toK_pure_ret h hh
  lab h hh := I.toK_pure_lab h hh

variable {I}

/-- Soundness of EEC†, with iter-unif and fix-unif for pure `h`, in every Elgot model
(proofs.md §8.7, without the proviso). -/
theorem sound_cmp_pure {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P}
    (h : CEq Side.pure t t') : I.interpC t = I.interpC t' :=
  sound_cmp I.validates_pure h

/-- Soundness for values of EEC†, with iter-unif and fix-unif for pure `h`, in every Elgot
model. -/
theorem sound_val_pure {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A}
    (h : VEq Side.pure v v') : I.interpV v = I.interpV v' :=
  sound_val I.validates_pure h

end Interp

end EEC

end SSA
