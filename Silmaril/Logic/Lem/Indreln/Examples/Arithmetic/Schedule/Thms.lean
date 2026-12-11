module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Schedule.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Recovery
import Silmaril.Proofs.Logic.Lem.Indreln.Examples.Arithmetic.Schedule

/-! # Total witness search and reuse of the earlier mode -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Scheduled

open Core Generation Schedule
attribute [local instance] Peano.types

theorem add_complete : Complete Peano.model addPlan := Proofs.add_complete

def addRanking : RankingWith Peano.model eqs addPlan :=
  ⟨given, rank, by exact Proofs.add_decreases⟩

def addTrees (a b : Nat) : List (Witness Peano.types Fin.elim0 add 0) :=
  (addRanking.solve Peano.model eqs (inputs a b) ⟨rfl, rfl⟩).val

def addRows (a b : Nat) : List Nat := values Peano.model (addTrees a b)

theorem add_run (a b : Nat) :
    runWith Peano.model eqs addPlan (b+1) 0 (inputs a b) = .ok (addTrees a b) :=
  (addRanking.solve Peano.model eqs (inputs a b) ⟨rfl, rfl⟩).property

theorem add_trees (a b : Nat) (w : Witness Peano.types Fin.elim0 add 0) :
    w ∈ addTrees a b ↔ ∃ c, check Peano.model eqs w = some (triple a b c) :=
  Proofs.witnesses_iff add_complete (add_run a b) w

theorem add_rows (a b c : Nat) :
    c ∈ addRows a b ↔ triple a b c ∈ add.denotes Peano.model Fin.elim0 0 :=
  Proofs.values_iff add_complete (by simp [add, conjunctive]) (add_run a b) c

theorem add_produces : Produces addRows := fun p a c => (add_rows p a c).mpr

/-- Completeness of the earlier producer suffices. The guard in the
original block still checks its result at the preserved runtime. -/
theorem mul_complete {earlier} (he : Produces earlier) : Complete runtime (mulPlan earlier) :=
  Proofs.mul_complete he

def mulRanking (earlier : Nat → Nat → List Nat) : RankingWith runtime eqs (mulPlan earlier) :=
  ⟨given, rank, by exact Proofs.mul_decreases earlier⟩

def mulTrees (a b : Nat) : List (Witness Peano.types Fin.elim0 mul 0) :=
  ((mulRanking addRows).solve runtime eqs (inputs a b) ⟨rfl, rfl⟩).val

def mulRows (a b : Nat) : List Nat := values runtime (mulTrees a b)

theorem mul_run (a b : Nat) :
    runWith runtime eqs (mulPlan addRows) (b+1) 0 (inputs a b) = .ok (mulTrees a b) :=
  ((mulRanking addRows).solve runtime eqs (inputs a b) ⟨rfl, rfl⟩).property

theorem mul_trees (a b : Nat) (w : Witness Peano.types Fin.elim0 mul 0) :
    w ∈ mulTrees a b ↔ ∃ c, check runtime eqs w = some (triple a b c) :=
  Proofs.witnesses_iff (mul_complete add_produces) (mul_run a b) w

theorem mul_rows (a b c : Nat) :
    c ∈ mulRows a b ↔ triple a b c ∈ mul.denotes runtime Fin.elim0 0 :=
  Proofs.values_iff (mul_complete add_produces) (by simp [mul, conjunctive]) (mul_run a b) c

theorem add_eq (a b c : Nat) : c ∈ addRows a b ↔ a + b = c := by rw [add_rows, add_iff]

theorem mul_eq (a b c : Nat) : c ∈ mulRows a b ↔ a * b = c := by rw [mul_rows, runtime_eq, mul_iff]

/-- The generated list has exactly one occurrence, and its entire tree
agrees with the independent structural construction. -/
theorem addTrees_eq (a b : Nat) : addTrees a b = [(addition a b).2] :=
  Proofs.singleton (runWith_length_le_one _ _ Proofs.add_single (add_run a b))
    ((add_trees a b _).mpr ⟨_, addition_checked a b⟩)

theorem addRows_eq (a b : Nat) : addRows a b = [a + b] :=
  Proofs.singleton (Proofs.values_short (runWith_length_le_one _ _ Proofs.add_single (add_run a b)))
    ((add_eq a b _).mpr rfl)

theorem mul_single : SingleBranch (mulPlan addRows) :=
  Proofs.mul_single (by intro a b; rw [addRows_eq]; exact le_rfl)

theorem mulTrees_eq (a b : Nat) : mulTrees a b = [(multiplication a b).2] :=
  Proofs.singleton (runWith_length_le_one _ _ mul_single (mul_run a b))
    ((mul_trees a b _).mpr ⟨_, multiplication_checked a b⟩)

theorem mulRows_eq (a b : Nat) : mulRows a b = [a * b] :=
  Proofs.singleton (Proofs.values_short (runWith_length_le_one _ _ mul_single (mul_run a b)))
    ((mul_eq a b _).mpr rfl)

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Scheduled
