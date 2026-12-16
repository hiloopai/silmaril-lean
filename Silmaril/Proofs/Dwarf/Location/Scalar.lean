module

public import Silmaril.Dwarf.Location.Scalar.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf.Location

private theorem bind_ok {α β : Type} {x : Except ScalarError α}
    {f : α → Except ScalarError β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

theorem evalScalar_lt (width : Nat) (reg load : Nat → Option Nat) (initial : Option Nat)
    (bytes : List UInt8) (x : Nat) (h : evalScalar width reg load initial bytes = .ok x) :
    (width = 4 ∨ width = 8) ∧ x < 2 ^ (8 * width) := by
  simp only [evalScalar, bind_ok] at h
  obtain ⟨size, hs, ops, _, rest⟩ := h
  have hw : (width = 4 ∨ width = 8) ∧ size.bytes = width := by
    unfold scalarSize at hs
    split at hs <;> cases hs <;> simp [Size.bytes]
  refine ⟨hw.1, ?_⟩
  rw [← hw.2]
  change x < size.modulus
  split at rest
  · cases rest
  · simp only [bind_ok] at rest
    obtain ⟨_, _, stack, _, top⟩ := rest
    cases stack with
    | nil => cases top
    | cons y ys =>
      change scalarWord size y = .ok x at top
      unfold scalarWord at top
      split at top <;> grind

end Silmaril.Proofs.Dwarf.Location
