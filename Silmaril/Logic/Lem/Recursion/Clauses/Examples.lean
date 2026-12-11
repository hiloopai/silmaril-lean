module

public import Silmaril.Logic.Lem.Recursion.Clauses.Pats3
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses.Pats3
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # All-input equations for the literal Pats3 definitions -/

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Pats3
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000
attribute [local irreducible] plan linked
variable (isa : Bool)

theorem add_eq : test41 isa = Nat.add := Proofs.add_eq isa

theorem hit (x y : Nat) (xs : List Nat) : test42 isa (x :: xs) y = x + y := by
  have h : test42 isa (x :: xs) y = test41 isa x y := by cases isa <;> lem_rfl
  rw [h, add_eq]; rfl

/-- Zero is the selected logical point. There is no Lem row for this input. -/
theorem miss (y : Nat) : test42 isa [] y = 0 := by cases isa <;> lem_rfl

theorem strict_rejects :
    (linkFilesWith _ _ (adapter (plan isa)).hooks files.val).isOk = false := by cases isa <;> lem_rfl

theorem pair_eq (x y : Nat) : test43 isa (x, y) = x + y := by
  have h : test43 isa (x, y) = test41 isa x y := by cases isa <;> lem_rfl
  rw [h, add_eq]; rfl

theorem peer_eq (x : Nat) : test45 isa x = x + 2 := Proofs.peer_eq isa x

theorem fold_eq : test44 isa = Sum.total 2 := Proofs.fold_eq isa

theorem cons_eq (x : Nat) (xs : List Nat) : test44 isa (x :: xs) = test45 isa x + test44 isa xs := by
  rw [fold_eq, peer_eq]; rfl

theorem correct : Sum.Correct (plan isa) (linked isa).development 2 (add isa) (fold isa) (next isa) := by
  intro δ
  rw [show δ = Fin.elim0 from funext fun i => i.elim0]
  exact ⟨add_eq isa, fold_eq isa, funext (peer_eq isa)⟩

/-- The three equations hold together with both public symbols retained. -/
theorem joint : Sum.Targets (plan isa) (std isa) (linked isa).development 2 (fold isa) (next isa) :=
  Sum.Correct.targets (plan isa) (std isa) (linked isa).development (correct isa)

theorem saved : ((linked isa).development.world.bodyAt (fold isa).key).isSome := by cases isa <;> lem_rfl

/-- Read the installed body in the generated HOL4 family and Isabelle frame. -/
theorem targets (V : HOL4.FromLem.Family.Vocabulary 0) :
    (fold isa).readHOL4 (saved isa) V "Pats3.test44" Fin.elim0 = Sum.total 2 ∧
    (fold isa).readIsabelle (saved isa) Fin.elim0 = Sum.total 2 :=
  ⟨((fold isa).readHOL4_eq ..).trans (fold_eq isa), ((fold isa).readIsabelle_eq ..).trans (fold_eq isa)⟩

end Silmaril.Logic.Lem.Recursion.Clauses.Pats3
