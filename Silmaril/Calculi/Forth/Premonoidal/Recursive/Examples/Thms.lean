module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Examples

/-! # Unbounded polling, silent divergence, and the boundary at explicit faults -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
open Typed Concrete
open Denotation.Examples (rules)
open scoped Elgot.Nondet

variable (m : Type → Type) [Monad m] [LawfulMonad m]

theorem realizes : Realizes (raw m) (countdown m) := Proofs.realizes m

variable [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]

/-- The recursive poll terminates from every counter value. The pending
literal executes when the saved caller resumes. -/
theorem result (w : Nat) :
    (run rules definitions (countdown m) poll Data.empty).run w =
      pure (Data.empty.push true, 0) :=
  Proofs.result m w

theorem framed_result {s : Shape Unit} (xs : Stack spec s) (w : Nat) :
    Denotation.code rules (raw m) [.call true, .lit true] ⟨xs.val, w⟩ =
      pure (.ok ⟨true :: xs.val, 0⟩) := by
  have he := code_frame rules definitions (realizes m) poll Data.empty xs w
  rw [result, map_pure] at he
  exact he

theorem graph_realizes : Realizes (Denotation.relational (Effects.graph (raw Id))) (countdown SetM) :=
  Proofs.graph_realizes

/-- The separate transition rules give exactly this final world and stack. -/
theorem countdown_exec (w : Nat) (r : Effects.Reply Bool Nat) :
    Effects.Exec rules (Effects.graph (raw Id)) (Denotation.Examples.poll w) r ↔
      r = .ok ⟨[true], 0⟩ :=
  Proofs.countdown_exec w r

example : Effects.run rules (raw Id) 24 (Denotation.Examples.poll 2) =
    .inl (.ok ⟨[true], 0⟩) := rfl

/-- A syntactically well-typed self-call has no finite result. -/
theorem spin_empty (y : Stack spec [] × Nat) :
    ¬ y ∈ₘ (run Denotation.Examples.spin spinBodies (countdown SetM) (spinCall true)
      Data.empty).run 0 :=
  Proofs.spin_empty y

/-- Changing the primitive relation to admit a terminal fault invalidates
the typed success contract even though the same dictionary still checks. -/
theorem fault_not_realizable (h : Prefix spec (StateT Nat SetM)) :
    ¬ Realizes (Denotation.relational Denotation.Examples.channel) h :=
  Proofs.fault_not_realizable h

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
