module

/-! # Proof helpers for fallible Bindings traversals -/

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Result

theorem bind_ok {α β ε : Type} (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

theorem mapError_ok {α ε δ : Type} (r : Except ε α) (f : ε → δ) (v : α) :
    r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

theorem ite_ok {α ε : Type} (p : Prop) [Decidable p] (yes no : Except ε α) (v : α) :
    (if p then yes else no) = .ok v ↔
      (p ∧ yes = .ok v) ∨ (¬p ∧ no = .ok v) := by
  split <;> simp_all

theorem pure_ok {α ε : Type} (x y : α) :
    (pure x : Except ε α) = .ok y ↔ x = y := by
  change Except.ok x = Except.ok y ↔ _
  simp

end Silmaril.Proofs.Dwarf.Bindings.Result
end
