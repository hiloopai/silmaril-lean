module

public import Silmaril.SSA.ModelPurity.Defs
import Silmaril.Proofs.SSA.ModelPurity.Predicate
import Silmaril.Proofs.SSA.ModelPurity.Agreement

/-!
# Neel Krishnaswami's *SSA v2*, §8.12

The main statements `PureInterp.toK_pure_ret` and `PureInterp.toK_pure_lab`
quantify over `Model V`. Even the interpretations of effectful instructions
are unnecessary. The last two comparisons identify the new semantics with
the interpretation from §8.4 on the common domain.
-/

public section

namespace Silmaril.SSA.ModelPurity

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Model (Pres)

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {S : Sig} {N : Model V}

/-- On good copowers the logical criterion is exact, even for maps
that need not be denotations of terms. -/
theorem pres_iff_pure {A B Γ : V} {X Y : N.Obj}
    {cX : Model.Copow N N.I A X} {cY : Model.Copow N N.I B Y}
    {kX : Model.Code N X} {kY : Model.Code N Y}
    (gX : cX.Good kX) (gY : cY.Good kY) (f : Γ ⟶ N.hom X Y) :
    Pres kX kY f ↔ ∃ w : Γ ⊗ A ⟶ B, Model.toK cX cY f = N.Kd.pure w :=
  ⟨Model.toK_pure_of_pres gX gY, Proofs.pres_of_pure gX gY⟩

namespace PureInterp

variable (I : PureInterp S N) {Γ : EEC.Ctx S} {Δ : Stoup S} {Q : CTy S.Base}

/-- Lemma 2 in both directions, over every reindexing of the context. -/
theorem fundamental (t : Cmp S Γ Δ Q) (h : t.isPure = true) :
    Pres (I.stpCodeD Δ) (I.codeD Q) (I.cmp t h) ∧
      Pres (N := N.dual) (I.codeL Q) (I.stpCodeL Δ) (I.cmp t h) :=
  Proofs.fundamental I t h

/-- Lemma 3, including sums and the empty returner. -/
theorem good_ret : (R : RTy S.Base) → (I.ret R).Good (I.codeD R.toC)
  | .ret _ => Model.Copow.Good.free _ _
  | .oplus R R' => (good_ret R).sum (good_ret R')
  | .empty => Model.Copow.Good.zero _

/-- Dual lemma 3, including products and the terminal label. -/
theorem good_lab : (L : LTy S.Base) →
    Model.Copow.Good (N := N.dual) (I.lab L) (I.codeL L.toC)
  | .arr _ => Model.Copow.Good.free _ _
  | .with_ L L' => (good_lab L).sum (good_lab L')
  | .top => Model.Copow.Good.zero _

/-- §8.12(a). The value map runs in the same direction as the computation. -/
theorem toK_pure_ret {R R' : RTy S.Base} (t : Cmp S Γ (some R.toC) R'.toC)
    (h : t.isPure = true) :
    ∃ w : I.ctx Γ ⊗ I.vt R.car ⟶ I.vt R'.car,
      Model.toK (I.ret R) (I.ret R') (I.cmp t h) = N.Kd.pure w :=
  Model.toK_pure_of_pres (I.good_ret R) (I.good_ret R') (I.fundamental t h).1

/-- §8.12(b). The value map reverses the direction between labels. -/
theorem toK_pure_lab {L' L : LTy S.Base} (t : Cmp S Γ (some L'.toC) L.toC)
    (h : t.isPure = true) :
    ∃ w : I.ctx Γ ⊗ I.vt L.car ⟶ I.vt L'.car,
      Model.toK (M := N.dual) (I.lab L) (I.lab L') (I.cmp t h) = N.Kl.pure w :=
  Model.toK_pure_of_pres (N := N.dual) (I.good_lab L) (I.good_lab L') (I.fundamental t h).2

end PureInterp

variable {M : ElgotModel V} (I : EEC.Interp S M)

theorem ctx_eq (Γ : EEC.Ctx S) : (restrict I).ctx Γ = I.ctx Γ :=
  Proofs.ctx_eq I Γ

/-- The source objects agree by `ctx_eq`, hence the heterogeneous equality. -/
theorem val_agrees {Γ : EEC.Ctx S} {A} (t : Val S Γ A) (h : t.isPure = true) :
    HEq ((restrict I).val t h) (I.interpV t) :=
  Proofs.val_agrees I t h

theorem cmp_agrees {Γ : EEC.Ctx S} {Δ P} (t : Cmp S Γ Δ P) (h : t.isPure = true) :
    HEq ((restrict I).cmp t h) (I.interpC t) :=
  Proofs.cmp_agrees I t h

end Silmaril.SSA.ModelPurity
