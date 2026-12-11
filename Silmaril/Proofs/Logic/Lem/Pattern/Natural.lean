module

public import Silmaril.Logic.Lem.Pattern.Observation.Defs

public section

namespace Silmaril.Logic.Lem.Pattern.Proofs

theorem successors (k x : Nat) (h : (Cube.successors k).accepts (.nat x)) :
    ∃ y, x = y + k ∧ ∀ p, Bits.nat y p = Bits.nat x (List.replicate k false ++ p) := by
  induction k generalizing x with
  | zero => exact ⟨x, rfl, fun _ => rfl⟩
  | succ k ih =>
    cases x with
    | zero => exact Bool.noConfusion (h _ (.head _))
    | succ x =>
      obtain ⟨y, eq, bits⟩ := ih x (fun t ht => h _ (.tail _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
      exact ⟨y, by omega, fun p => by simpa [List.replicate_succ, Bits.nat, Bits.node] using bits p⟩

theorem numeral (k x : Nat) (h : (Cube.numeral k).accepts (.nat x)) : x = k := by
  obtain ⟨y, eq, bits⟩ := successors k x (fun t ht => h t (List.mem_append_left _ ht))
  have e := h (List.replicate k false, false) (List.mem_append_right _ (.head _))
  have hz : Bits.nat y [] = false := by simpa [bits] using e
  cases y with
  | zero => simpa using eq
  | succ _ => cases hz

end Silmaril.Logic.Lem.Pattern.Proofs
