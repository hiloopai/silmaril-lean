module

public import Silmaril.Semantics.Relational.UB.WP.Thms

/-!
Checked examples for catastrophic sequencing and its weakest preconditions, using only the
public interface. The guard below is a local example of assertion semantics, not a canonical
UB type or `assert'` operation.
-/

namespace Silmaril.Relational.UB.WPExamples

open Catastrophic

/-- Local example: a true guard succeeds with `()`, a false guard is catastrophic. -/
private noncomputable def guard (P : Prop) [Decidable P] : Catastrophic Unit :=
  if P then pure () else ⊤

private theorem wp_guard (P : Prop) [Decidable P] (Q : Unit → Prop) :
    wp Q (guard P) ↔ P ∧ Q () := by
  unfold guard; split <;> simp [*]

-- A guard followed by a continuation needs the guard and the continuation's WP.
example (P : Prop) [Decidable P] (k : Unit → Catastrophic Nat) (Q : Nat → Prop) :
    wp Q (bind (guard P) k) ↔ P ∧ wp Q (k ()) := by
  rw [wp_bind, wp_guard]

-- Flat nonempty success for the same guard: a deterministic successful output carries the total post.
example (P : Prop) [Decidable P] (Q : Unit → Prop) : nonemptyWp Q (guard P) ↔ P ∧ Q () := by
  unfold guard; split <;> simp [*]

-- Fail closed.
example : ¬ wp (fun _ : Nat => True) ⊤ := wp_top
example : ¬ nonemptyWp (fun _ : Nat => True) ⊤ := nonemptyWp_top

-- The empty first stage reaches no continuation, even an always-`⊤` one,
-- and passes the liberal WP vacuously but not nonempty success.
example : bind (defined (∅ : Set Nat)) (fun _ => (⊤ : Catastrophic Nat)) = defined ∅ :=
  bind_empty _
example : wp (fun _ : Nat => False) (bind (defined (∅ : Set Nat)) fun _ => ⊤) := by simp
example : ¬ nonemptyWp (fun _ : Nat => True) (defined ∅) := nonemptyWp_bot

-- A reached `⊤` dominates other ordinary successors.
example : bind (defined ({0, 1} : Set Nat)) (fun n => if n = 0 then pure 5 else ⊤) = ⊤ :=
  bind_defined_of_top ⟨1, by simp, by simp⟩

-- `⊤` is not the full defined set.
example : (⊤ : Catastrophic Nat) ≠ defined Set.univ := WithTop.top_ne_coe

-- A pure function: the WP is the preimage; the trivial post is always safe.
example (f : Nat → Nat) (Q : Nat → Prop) (n : Nat) : wp Q (pure (f n)) ↔ Q (f n) := wp_pure _
example (n : Nat) : wp (fun _ => True) (pure n) := (wp_true_iff _).mpr (pure_ne_top n)

-- Explicit sequencing: a reason in a reached continuation collapses to `⊤`.
example :
    (Explicit.bind (Explicit.defined {0} : Explicit Nat Bool)
      (fun _ => (Explicit.undefined true : Explicit Nat Bool))).collapse = ⊤ := by
  rw [Explicit.collapse_bind, Explicit.collapse_defined]
  exact bind_defined_of_top (k := fun _ => (Explicit.undefined true : Explicit Nat Bool).collapse)
    ⟨0, rfl, Explicit.collapse_undefined true⟩

end Silmaril.Relational.UB.WPExamples
