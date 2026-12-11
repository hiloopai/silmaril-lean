module

public import Silmaril.Logic.Lem.Library.Strings.Compare.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
import Silmaril.Proofs.Logic.Lem.Library.Strings.Compare

/-! # The selected inline comparison always reports a tie -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.Compare
open Core
attribute [local irreducible] linked symbol equal
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

theorem compare_eq (x y : Str t on) :
    (symbol t on).apply Fin.elim0 x y =
      cast (congrArg (@Val 0 (D t on) Fin.elim0) (result_eq t on).symm) ((equal t on).apply Fin.elim0) :=
  Proofs.compare_eq t on x y

open HOL4.FromLem

/-- Both typed translations compare the live symbol with the two-argument constant. -/
theorem targets (V : Family.Vocabulary 0) :
    Family.family.holds (model t on) (HOL4.FromLem.Basic.comparison V (comparator t on) (tie t on)) ∧
    ToIsabelle.family.holds (model t on) (ToIsabelle.comparison (comparator t on) (tie t on)) :=
  ⟨(HOL4.FromLem.Basic.comparison_iff ..).mpr (Proofs.both t on),
    (ToIsabelle.comparison_iff ..).mpr (Proofs.both t on)⟩

theorem string_carrier : Str t on = List UInt8 :=
  congrArg (fun T => @Val 0 T Fin.elim0 Scalar.string) (linked t on).prepared.scalars.eq_types.symm

/-- Empty input and a single zero byte witness the failure to reflect equality. -/
theorem distinct_tie : ∃ x y : Str t on, x ≠ y ∧
    (symbol t on).apply Fin.elim0 x y = (symbol t on).apply Fin.elim0 x x := by
  obtain ⟨x, y, h⟩ : ∃ x y : Str t on, x ≠ y := by
    rw [string_carrier]; exact ⟨[], [0], by simp⟩
  exact ⟨x, y, h, (compare_eq t on x y).trans (compare_eq t on x x).symm⟩

end Silmaril.Logic.Lem.Library.Strings.Compare
