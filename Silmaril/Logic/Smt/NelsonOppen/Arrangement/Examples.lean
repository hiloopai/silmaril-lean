module

public import Silmaril.Logic.Smt.NelsonOppen.Arrangement
meta import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Thms
meta import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Defs

/-! Executable enumeration and satisfaction examples for sorted arrangements. -/

namespace Silmaril.Logic.Smt.NelsonOppen.Arrangement.Examples

-- Only variables 0 and 1 share a sort. Their equality bit determines the arrangement.
private def mixed : Fin 3 → Bool := fun i => i.val == 2

#guard (enumerate mixed).card == 2

-- An empty context has the one empty arrangement, even for an infinite sort type.
#guard (enumerate (fun i : Fin 0 => (i.val : Nat))).card == 1

-- Adjacent indices are related. The endpoints witness a transitivity failure.
private def adjacent : Matrix (fun _ : Fin 3 => ()) :=
  fun p => decide (p.val.1.val ≤ p.val.2.val + 1 ∧ p.val.2.val ≤ p.val.1.val + 1)

#guard !(decide adjacent.Valid)

private def equalValues (_ : Fin 3) : Nat := 0
private def distinctValues (i : Fin 3) : Nat := i.val

private def equality : Arrangement mixed := ofAssignment (A := fun _ => Nat) equalValues
private def disequality : Arrangement mixed := ofAssignment (A := fun _ => Nat) distinctValues

private def x : Fiber mixed false := ⟨0, rfl⟩
private def y : Fiber mixed false := ⟨1, rfl⟩

#guard equality.equal x y
#guard !(disequality.equal x y)

noncomputable section

open Silmaril.Logic.Institution.Examples

private abbrev signature : FOL.Signature where
  S := Bool
  Op := fun _ _ _ => PEmpty
  Rel := fun _ _ => PEmpty

private abbrev model : FOL.Structure signature where
  carrier := fun _ => Nat
  op := fun o _ => PEmpty.elim o
  rel := fun r _ => PEmpty.elim r

example : (equality.formula (Sg := signature)).Holds model equalValues :=
  (holds_formula_iff (Sg := signature) equality).mpr
    (realizes_ofAssignment (A := fun _ => Nat) equalValues)

example : (disequality.formula (Sg := signature)).Holds model distinctValues :=
  (holds_formula_iff (Sg := signature) disequality).mpr
    (realizes_ofAssignment (A := fun _ => Nat) distinctValues)

example : ¬ (equality.formula (Sg := signature)).Holds model distinctValues := by
  intro h
  have he := (holds_formula_iff (Sg := signature) equality).mp h false x y
  exact Nat.zero_ne_one (he.mp rfl)

end

end Silmaril.Logic.Smt.NelsonOppen.Arrangement.Examples
