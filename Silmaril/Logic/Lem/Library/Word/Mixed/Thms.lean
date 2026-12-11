module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Mixed

/-! # The compiled casts in a single mixed-width world -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed

/-- Recover the entire function for either target and HOL4 index choice. -/
theorem value_eq (b : Backend) (wide sign : Bool) : value b wide (name wide sign) = some (operation wide sign) :=
  Proofs.value_eq b wide sign

/-- Includes existence of the development and of each resolved symbol. -/
theorem targets (b : Backend) (wide sign : Bool) :
    ∃ (d : Dev b) (x : Shallow.Value d ["Client", name wide sign] (scheme wide)),
      Clients.link dimindex b client.val = .ok d ∧ Targets d wide sign x :=
  Proofs.targets b wide sign

/-- The byte 130 has signed value −126. Its 16-bit representation differs
according to whether the widening propagates the sign. -/
theorem byte130 (b : Backend) :
    (value b true (name true true)).map (fun f => (f (BitVec.ofNat _ 130)).toNat) = some 65410 ∧
    (value b true (name true false)).map (fun f => (f (BitVec.ofNat _ 130)).toNat) = some 130 := by
  rw [value_eq, value_eq]
  simp only [operation, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  rw [dimindex.size 8 (by decide) rfl, dimindex.size (dest true) (by decide) rfl]; decide

/-- Both narrowing operations retain the low seven bits. -/
theorem short130 (b : Backend) (sign : Bool) :
    (value b false (name false sign)).map (fun f => (f (BitVec.ofNat _ 130)).toNat) = some 2 := by
  rw [value_eq]
  cases sign <;> simp only [operation, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  all_goals rw [dimindex.size 8 (by decide) rfl, dimindex.size (dest false) (by decide) rfl]; decide

end Silmaril.Logic.Lem.Library.Word.Mixed
