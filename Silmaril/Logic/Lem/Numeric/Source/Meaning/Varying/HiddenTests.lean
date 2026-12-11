module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Imports
import Silmaril.Logic.Lem.Numeric.Shallow.Matrix
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Lean.Util.CollectAxioms

/-! # Checking the same interface at two different shapes of a four-element matrix -/

namespace Silmaril.Logic.Lem.Numeric.Matrix
open Source.Meaning.Varying (specialize_code specialize_value)
open Silmaril.Inst (Institution Comorphism)
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private abbrev arrow : Core.Ty 0 := .arr (Vector.vec .bool 4) .bool
private abbrev D := Vector.types (linked ht).prepared.types
private abbrev M : Core.Interpretation (linked ht).development.world.frag :=
  ⟨D ht, (linked ht).development.world.runtimeAt (carriers ht)⟩

private theorem one : ∃ u, (linked ht).specialize name [1,4,1,0] [.bool] arrow = .ok u :=
  (specializes ht ..).mpr ⟨by decide, by decide, rfl⟩

private theorem two : ∃ u, (linked ht).specialize name [2,2,1,0] [.bool] arrow = .ok u :=
  (specializes ht ..).mpr ⟨by decide, by decide, rfl⟩

private theorem selected {U : Core.TypeModel} (N : @Core.Model U (linked ht).development.world.frag) :
    Adapter.InstanceValue N (cell ht).family [1,4,1,0] [.bool] (one ht).choose.term ∧
    Adapter.InstanceValue N (cell ht).family [2,2,1,0] [.bool] (two ht).choose.term :=
  ⟨specialize_value _ (cell ht).resolves (cell ht).found (one ht).choose_spec N,
    specialize_value _ (cell ht).resolves (cell ht).found (two ht).choose_spec N⟩

-- Row one, column zero. Both functions have the same entire Core
-- arrow. A stride of one reads element one, a stride of two element two.
private theorem separate :
    letI := D ht
    (one ht).choose.term.value (M ht).terms Fin.elim0 ≠ (two ht).choose.term.value (M ht).terms Fin.elim0 := by
  let _ := D ht
  obtain ⟨_, h₁⟩ := imported ht 1 4 1 0 .bool (one ht).choose
  obtain ⟨_, h₂⟩ := imported ht 2 2 1 0 .bool (two ht).choose
  let xs : Fin 4 → Bool := fun i => i.val == 1
  exact fun bad => Bool.noConfusion ((h₁ xs).symm.trans ((congrFun bad xs).trans (h₂ xs)))

universe u z
private theorem reject {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
    (E : Development.Target.EquationCompiler c) (N : B.Mod (c.sig (linked ht).development.world.frag))
    (reduct : c.mod _ N = M ht) :
    ¬ (B.I.obj _).Sat N (E.emit (one ht).choose.term (two ht).choose.term) := by
  rw [E.sat, reduct, Lem.ToHOL.equation_holds_iff]
  exact fun h => separate ht (h Fin.elim0 (fun i => i.elim0))

open Development.Target in
private theorem targets (v : HOL4.FromLem.Family.Supply) :
    let x := (one ht).choose.term
    let y := (two ht).choose.term
    ¬ Lem.ToHOL.family.holds (M ht) (Lem.ToHOL.equation x y) ∧
    ¬ HOL4.FromLem.Family.family.holds (M ht) (HOL4.FromLem.Basic.comparison (v _) x y) ∧
    ¬ (ToIsabelle.Judgment.ofAssertion (ToIsabelle.comparison x y)).holds (ToIsabelle.expand (M ht)) :=
  ⟨reject ht hol _ rfl, reject ht (Development.Target.hol4 v) _ rfl,
    reject ht Development.Target.isabelle _ (ToIsabelle.restrict_expand _)⟩

run_cmd do
  for n in [``specialize_code, ``specialize_value, ``selected, ``separate, ``targets] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Matrix
