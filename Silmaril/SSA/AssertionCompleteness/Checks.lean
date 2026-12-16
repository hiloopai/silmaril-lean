module

public import Silmaril.SSA.AssertionCompleteness.Thms

/-! Checked applications of the new results on Neel Krishnaswami's
sequential calculus. See the [source guide](README.md). -/

namespace Silmaril.SSA.AssertionCompleteness

open _root_.SSA
open Nat.Partrec (Code)

example : Always Code.id :=
  (always_iff _).mpr (by simp [Code.eval_id])

example : ¬ Standard.LeftOnly Code.id := by
  rw [Standard.leftOnly_iff, Code.eval_id]
  exact not_not_intro trivial

example : Never (.rfind' (.const 1)) := by
  rw [never_iff]
  simp [Code.eval, Nat.unpaired, Code.eval_const]
  erw [Nat.rfind_dom]
  simp

example : ∃ t : Schema.Template, ¬ REPred (t.Valid (fun _ => True)) := by
  obtain ⟨t, _, h⟩ := Schema.schematic_limit
  exact ⟨t, h _ trivial⟩

example : ∃ t : Schema.Template, ¬ REPred (t.Valid (· = Schema.naturals)) := by
  obtain ⟨t, _, h⟩ := Schema.schematic_limit
  exact ⟨t, h _ rfl⟩

example : heapStraight (Γ := [V]) (l := .arr V) (.app .stoup (.var .z)) :=
  trivial

example : ¬ heapStraight (Γ := []) Flow.repeat.term := fun h => h.1

example : unitActions (S := Std.sig) (Γ := []) Flow.repeat.term := ⟨trivial, trivial, trivial⟩

example : ¬ Equivalent (stop (I := Std.model ℕ) (Γ := [])) spin :=
  (unguarded_nonunique _).2

end Silmaril.SSA.AssertionCompleteness
