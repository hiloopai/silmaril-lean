module

import Silmaril.SSA.ModelPurity.Uniformity.Thms

namespace Silmaril.SSA.ModelPurity

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

-- Instantiate both halves without either iteration operator or effectful instruction maps.
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {S : Sig} {N : Model V} (I : PureInterp S N) (Γ : EEC.Ctx S)

private def duplicate (L : LTy S.Base) : Cmp S Γ (some L.toC) (.with_ L.toC L.toC) :=
  .pair .stoup .stoup

example (L : LTy S.Base) :
    ∃ w : I.ctx Γ ⊗ (I.vt L.car ⊕ₒ I.vt L.car) ⟶ I.vt L.car,
      Model.toK (M := N.dual) (I.lab (.with_ L L)) (I.lab L) (I.cmp (duplicate Γ L) rfl) =
        N.Kl.pure w :=
  I.toK_pure_lab (L := .with_ L L) (L' := L) (duplicate Γ L) rfl

-- A returner-to-returner term with an intermediate product of computations.
private def pick (R : RTy S.Base) : Cmp S Γ (some R.toC) R.toC :=
  .fst (.pair .stoup .top)

example (R : RTy S.Base) :
    ∃ w : I.ctx Γ ⊗ I.vt R.car ⟶ I.vt R.car,
      Model.toK (I.ret R) (I.ret R) (I.cmp (pick Γ R) rfl) = N.Kd.pure w :=
  I.toK_pure_ret (pick Γ R) rfl

private abbrev noOps : Sig := ⟨Empty, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

-- The thunk example uses no instructions. Even the enlarged condition rejects it.
example : ¬ (closure Side.pure).ret (S₁ := .ret .unit) (S₁' := .ret .unit)
    (runThunk (S := noOps) .unit) :=
  runThunk_not_equiv_pure (TypeModel.relInterp noOps)

-- The same relational model admits nonfunctional changes of loop state.
private def choose : Unit × Unit → Set Bool := fun _ => Set.univ

example : ¬ ∃ w, choose = TypeModel.Rel.pure w := by
  rintro ⟨w, h⟩
  have bad := Set.ext_iff.mp (congrFun h ((), ())) (!(w ((), ())))
  simpa [choose, TypeModel.Rel.pure] using bad.mp (Set.mem_univ _)

end Silmaril.SSA.ModelPurity
