module

public import Silmaril.Calculi.ForspMeta.Choice
import Silmaril.Proofs.Calculi.ForspMeta.Relation

public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp Choice

theorem choice (enabled : Bool) (n : Nat) (r : ListResult String Nat Unit Nat) :
    Within lang (spec enabled) (n + 2) program r ↔
      enabled = true ∧ (success n = r ∨ refused = r) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, unfoldWithin]
  change Within lang (spec enabled) (n + 1) ⟨.force (.prim ()) .nil, program.store, []⟩ r ↔ _
  rw [unfoldWithin]
  change (∃ a, a ∈ replies enabled () program.store ∧
    continues lang (spec enabled) n (resume .nil [] a) r) ↔ _
  cases enabled
  · simp [replies]
  · simp only [replies, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, or_and_right,
      exists_or, exists_eq_left, true_and]
    change (Within lang (spec true) n ⟨.code .nil, { program.store with world := 1 }, []⟩ r ∨
      refused = r) ↔ _
    cases n with
    | zero => rw [within_zero]; rfl
    | succ n => rw [unfoldWithin]; rfl

end Silmaril.Calculi.ForspMeta.Proofs
