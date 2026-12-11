module

public import Silmaril.Logic.Lem.Indreln.Positive.Seen.Defs
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Targets
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Seen.Operands
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Seen.Steps
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Seen.Stages

/-! # The least model of the three rules in limit.lem -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Seen
open Core

variable (isa : Bool) (δ : TyEnv 0)

theorem agrees :
    letI := (world isa).types
    (group isa).Agrees (runtime isa) δ (meaning isa δ) (ok isa) :=
  Proofs.agrees isa δ

/-- All outputs of one step on an arbitrary candidate. -/
theorem steps (Y : Relations (world isa).types sig δ) (xs : Args (world isa).types sig δ 0) :
    xs ∈ step isa δ Y 0 ↔
      xs = row false 0 ∨ (∃ n, row false n ∈ Y 0 ∧ xs = row false (n + 1)) ∨
      ((∀ n, row false n ∈ Y 0) ∧ xs = row true 0) :=
  Proofs.steps isa δ Y xs

theorem monotone : Monotone (step isa δ) := Proofs.monotone isa δ

noncomputable abbrev least : Relations (world isa).types sig δ :=
  letI := (world isa).types
  denotes (runtime isa) δ (group isa).clauses (monotone isa δ)

theorem source_least :
    letI := (world isa).types
    IsLeast {Y | (group isa).Closed (runtime isa) δ (meaning isa δ) Y} (least isa δ) :=
  (agrees isa δ).isLeast (monotone isa δ)

theorem finite_iff (k : Nat) (b : Bool) (n : Nat) :
    row b n ∈ stage isa δ k 0 ↔ b = false ∧ n < k :=
  Proofs.finite_iff isa δ k b n

theorem omega_iff (b : Bool) (n : Nat) : row b n ∈ atOmega isa δ 0 ↔ b = false :=
  Proofs.omega_iff isa δ b n

theorem least_iff (b : Bool) (n : Nat) : row b n ∈ least isa δ 0 ↔ b = false ∨ n = 0 :=
  Proofs.least_iff isa δ (monotone isa δ) b n

/-- The whole relation stabilizes at the first successor of the union. -/
theorem successor : step isa δ (atOmega isa δ) = least isa δ :=
  Proofs.successor isa δ (monotone isa δ)

theorem first_at_successor :
    row true 0 ∉ atOmega isa δ 0 ∧ row true 0 ∈ step isa δ (atOmega isa δ) 0 := by
  rw [successor, omega_iff, least_iff]
  exact ⟨Bool.noConfusion, .inr rfl⟩

/-- Nonrecursive Core intersection of all closed predicate families. -/
noncomputable abbrev body := Compile.declaration (group isa).clauses (0 : Fin 1)

noncomputable abbrev compiled : Bool → Nat → Bool :=
  letI := (world isa).types
  (body isa).value (Indreln.Compile.model (runtime isa)) δ

theorem compiled_iff (b : Bool) (n : Nat) :
    compiled isa δ b n = true ↔ b = false ∨ n = 0 :=
  (Compile.eval_declaration (runtime isa) δ _ (monotone isa δ) (0 : Fin 1) (row b n)).trans
    (least_iff isa δ b n)

open HOL4.FromLem in
theorem hol4_iff (v : Family.Vocabulary 0) (stem : String) (b : Bool) (n : Nat) :
    letI := (world false).types
    Family.read v (body false) stem (Indreln.Compile.model (runtime false)) δ b n = true ↔
      b = false ∨ n = 0 := by
  rw [Family.read_eq]
  exact compiled_iff false δ b n

theorem isabelle_iff (b : Bool) (n : Nat) :
    letI := (world true).types
    (ToIsabelle.value (ToIsabelle.encodeTable (Indreln.Compile.model (runtime true)))
      (body true) δ (ULift.up b) n).down = true ↔ b = false ∨ n = 0 := by
  rw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable]
  exact compiled_iff true δ b n

end Silmaril.Logic.Lem.Indreln.Positive.Seen
