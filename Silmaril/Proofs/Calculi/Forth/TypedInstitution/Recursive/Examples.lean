module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples.Defs

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.Recursive.Examples

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution
open Silmaril.Calculi.Forth.TypedInstitution.Recursive
open Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples

theorem inline_action : countdownTarget.handled call = countdownTarget.handled unfolded := by
  funext x w
  let st : Effects.Store Bool Nat := ⟨x.val, w⟩
  change Denotation.code Denotation.Examples.rules countdownTarget.raw [.call true, .lit true] st =
    Denotation.code Denotation.Examples.rules countdownTarget.raw ([.prim (), .branch true false] ++ [.lit true]) st
  rw [Denotation.code_call, Denotation.code_append]
  rfl

theorem call_iff (w : Nat) (r : Effects.Reply Bool Nat) :
    (⟨[], w⟩, r) ∈ concrete.behavior (categorical (possible identity)) call ↔ r = .ok ⟨[true], 0⟩ := by
  rw [adequate]
  have e := Premonoidal.Recursive.Examples.countdown_exec w r
  exact ⟨fun h => e.mp h.2, fun h => ⟨⟨.nil, trivial⟩, e.mpr h⟩⟩

theorem mark_iff (w : Nat) (r : Effects.Reply Bool Nat) :
    (⟨[], w⟩, r) ∈ concrete.behavior (categorical (possible identity)) mark ↔ r = .ok ⟨[true], w⟩ := by
  rw [adequate]
  have hit : Effects.Runs Denotation.Examples.rules (Effects.graph (Premonoidal.Recursive.Examples.raw Id))
    2 (.start [.lit true] [] w) (.inl (.ok ⟨[true], w⟩)) := .step .lit (.halt .done)
  exact ⟨fun ⟨_, _, hr⟩ => (hr.terminal_unique hit).2, fun eq => eq.symm ▸ ⟨⟨.nil, trivial⟩, _, hit⟩⟩

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.Recursive.Examples
