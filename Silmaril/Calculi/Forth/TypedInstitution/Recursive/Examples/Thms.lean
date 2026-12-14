module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Recursive.Examples

/-! Recursive unfolding preserves full equality. Removing the poll
changes the observable world even when the stack values agree. -/

public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples

open Elgot

theorem inline_action : countdownTarget.handled call = countdownTarget.handled unfolded :=
  Proofs.Calculi.Forth.TypedInstitution.Recursive.Examples.inline_action

theorem inline_eq {R : Recursive Unit SetM → Typed.Shape Unit → Typed.Shape Unit → Type*}
    (view : ∀ d i o, d.Action i → Set (R d i o)) :
    concrete.Sat (categorical view) ⟨_, _, .eq call unfolded⟩ :=
  (sat_iff concrete view _).mpr (congrArg (view countdownTarget [] [()]) inline_action)

theorem inline_operational (s : Typed.Shape Unit) :
    (forget identity concrete).Sat (OpenSystem.operational Unit)
      ⟨_, _, .eq (call.frame s) (unfolded.frame s)⟩ :=
  (execution_iff identity concrete _).mp (possible_frame_eq identity concrete _ _ s (inline_eq _))

theorem call_iff (w : Nat) (r : Effects.Reply Bool Nat) :
    (⟨[], w⟩, r) ∈ concrete.behavior (categorical (possible identity)) call ↔ r = .ok ⟨[true], 0⟩ :=
  Proofs.Calculi.Forth.TypedInstitution.Recursive.Examples.call_iff w r

theorem mark_iff (w : Nat) (r : Effects.Reply Bool Nat) :
    (⟨[], w⟩, r) ∈ concrete.behavior (categorical (possible identity)) mark ↔ r = .ok ⟨[true], w⟩ :=
  Proofs.Calculi.Forth.TypedInstitution.Recursive.Examples.mark_iff w r

theorem not_refinement : ¬ concrete.Sat (categorical (possible identity)) ⟨_, _, .le call mark⟩ := by
  intro h
  cases (mark_iff 1 _).mp (h ((call_iff 1 _).mpr rfl))

theorem framed_not_refinement {s : Typed.Shape Unit} (tail : Typed.Stack countdownTarget.sig.spec s) :
    ¬ (forget identity concrete).Sat (OpenSystem.operational Unit)
      ⟨_, _, .le (call.frame s) (mark.frame s)⟩ :=
  fun h => not_refinement ((frame_le_iff identity concrete call mark tail).mp
    ((execution_iff identity concrete _).mpr h))

end Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples
