module

public import Silmaril.Machine.VirtualAddress.Order.Defs

public section

namespace Silmaril.Machine.VirtualAddress.Proofs

open Address

variable {w : Width} {p : Part} {e : Endpoints}

theorem join_le_join (x y : Halves w e) :
    join x ≤ join y ↔ Sum.Lex (· ≤ ·) (· ≤ ·) x y := by
  cases x <;> cases y
  · exact ⟨fun h => .inl h, fun h => by cases h; assumption⟩
  · exact ⟨fun _ => .sep _ _, fun _ => (join_low_lt_high _ _).le⟩
  · exact ⟨fun h => ((join_low_lt_high _ _).not_ge h).elim, fun h => nomatch h⟩
  · exact ⟨fun h => .inr h, fun h => by cases h; assumption⟩

theorem bounds (x : Address w p e) : first w p e ≤ x ∧ x ≤ last w p e := by
  change (firstWord w p e).toNat ≤ x.raw.toNat ∧ x.raw.toNat ≤ (lastWord w p e).toNat
  have hr := x.inRange
  have he := x.allowed
  have hn := x.raw.toNat_lt_size
  simp only [Endpoints.allows, ne_eq, ← UInt64.toNat_inj] at he
  cases p <;> cases e <;> cases w <;>
    simp [InRange, firstWord, lastWord, Width.halfSize, Width.bits, UInt64.size] at * <;> omega

end Silmaril.Machine.VirtualAddress.Proofs
