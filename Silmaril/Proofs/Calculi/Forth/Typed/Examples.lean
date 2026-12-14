module

public import Silmaril.Calculi.Forth.Typed.Thms
public import Silmaril.Calculi.Forth.Typed.Examples.Defs

/-! # Verified dictionary, overloaded duplication and self recursion -/

public section
namespace Silmaril.Calculi.Forth.Typed.Proofs

open Examples

theorem dict_typed : DictTyped spec sig machine.dict := by
  intro n e he
  cases n <;> cases he
  · exact ⟨_, rfl, ⟨.cons (.lit (.inr 7 : Cell)) .nil⟩⟩
  · exact ⟨_, rfl, ⟨.cons (.lit (.inr 9 : Cell)) .nil⟩⟩
  · exact ⟨_, rfl, ⟨loop⟩⟩

theorem primitive_safe : SafePrim spec machine := by
  rintro _ _ _ ⟨_, ⟨t, rfl⟩, _, rfl, rfl⟩ ⟨_, hs⟩
  cases hs with
  | cons ha rest => exact ⟨⟨_, .cons ha (.cons ha rest)⟩, rfl⟩

theorem loop_forever (fuel : Nat) (xs : List Cell) (ks : List (Code Cell Examples.Name Unit)) :
    machine.run fuel ⟨[.call .loop], xs, ks⟩ = none := by
  induction fuel generalizing ks with
  | zero => rfl
  | succ n ih => exact ih ([] :: ks)

theorem loop_not_finite {o : Shape Kind} (f : Finite spec machine.dict [.call .loop] [] o) :
    False := by
  obtain ⟨n, hn⟩ := f.total primitive_safe ⟨[], .nil⟩
  have h := hn n (Nat.le_refl n)
  rw [loop_forever] at h
  cases h

end Silmaril.Calculi.Forth.Typed.Proofs
