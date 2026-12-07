module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof

open Body1

/-- The projected datatype conclusion holds for every typed operand, with no
queue, tracker, model, or solver-proof hypothesis. -/
theorem null_inversion {Addr : Type} (p : Pointer Addr) :
    Pointer.null = p ∨ p.isNull = false := by
  cases p <;> simp [Pointer.isNull]

/-- Acceptance links the projected constructor and recognizer to exactly the
symbols interpreted by `null_inversion`. The live projection supplies the
cross-boundary identity between those ordinals and the solver declarations. -/
theorem rule_symbols {n : Node} (h : rule n = true) :
    n.constructorTag = 1 ∧ n.eqOperand = 0 ∧ n.recognizerTag = 1 ∧ n.testOperand = 0 := by
  simpa [rule, Bool.and_eq_true, and_assoc] using h

/-- All valuations satisfy this one projected node. This does not validate any
other proof node or establish that the queue is unsatisfiable. -/
theorem rule_sound {n : Node} (h : rule n = true) {Addr : Type} (v : Nat → Pointer Addr) :
    holds n v := by
  obtain ⟨hc, hx, ht, hy⟩ := rule_symbols h
  refine ⟨.null, .null, by rw [hc]; rfl, by rw [ht]; rfl, ?_⟩
  rw [hx, hy]; cases v 0 <;> simp

theorem sound_of_check {c : Capture} {n : Node} (h : check c n = true)
    {Addr : Type} (v : Nat → Pointer Addr) : holds n v :=
  rule_sound (by simp only [check, Bool.and_eq_true] at h; exact h.2) v

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof
