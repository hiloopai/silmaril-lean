module

public import Silmaril.Logic.HOL4.FromLem.Indreln.Thms
public import Silmaril.Logic.Lem.Indreln.Examples.Thms

@[expose] public section

/-! # Generated Peano addition and multiplication predicates -/

namespace Silmaril.Logic.HOL4.FromLem.Positive.Examples

open Lem Lem.Indreln Lem.Indreln.Examples
attribute [local instance] Peano.types

variable (V : Family.Vocabulary 0)

/-- Read the newly defined HOL4 symbols. The second block's parent
interprets the previous Lem block by the checked Core expansion. -/
noncomputable def plus : Nat → Nat → Nat → Bool := predicates V add Peano.model Fin.elim0 0
noncomputable def times : Nat → Nat → Nat → Bool := predicates V mul (Compile.extend add Peano.model) Fin.elim0 0

theorem plus_iff (a b c : Nat) : plus V a b c = true ↔ a + b = c := by
  change triple a b c ∈ relations (predicates V add Peano.model Fin.elim0) 0 ↔ _
  rw [exact_relations]; exact add_iff a b c

theorem times_iff (a b c : Nat) : times V a b c = true ↔ a * b = c := by
  change triple a b c ∈ relations (predicates V mul (Compile.extend add Peano.model) Fin.elim0) 0 ↔ _
  rw [exact_relations]; exact mul_iff a b c

theorem times_succ (a b c : Nat) :
    times V a (b + 1) c = true ↔ ∃ p, times V a b p = true ∧ plus V p a c = true := by
  simp [times_iff, plus_iff, Nat.mul_succ]

example : times V 2 3 6 = true ∧ times V 2 3 5 ≠ true := by simp [times_iff]

end Silmaril.Logic.HOL4.FromLem.Positive.Examples
