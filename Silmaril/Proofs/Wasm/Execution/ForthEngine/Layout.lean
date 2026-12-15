module

public import Silmaril.Wasm.Execution.ForthEngine.Defs

/-! Separate the header and lane offsets from the sixteen-byte record index. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Proofs

private theorem header_lt (h : Header) : h.offset < 16 := by cases h <;> decide

private theorem lane_lt (l : Lane) : l.offset < 16 := by cases l <;> decide

theorem address_injective : Function.Injective Loc.address := by
  rintro (h | ⟨l, i⟩) (g | ⟨r, j⟩) eq <;> simp only [Loc.address] at eq
  · cases h <;> cases g <;> cases eq <;> rfl
  · have := header_lt h
    omega
  · have := header_lt g
    omega
  · have := lane_lt l
    have := lane_lt r
    have ij : i = j := BitVec.eq_of_toNat_eq (by omega)
    have off : l.offset = r.offset := by omega
    subst j
    cases l <;> cases r <;> cases off <;> rfl

theorem aligned (q : Loc) : q.address % 4 = 0 := by
  cases q with
  | hdr h => cases h <;> decide
  | slot l i => cases l <;> simp only [Loc.address, Lane.offset] <;> omega

theorem disjoint {a b : Loc} (hne : a ≠ b) :
    a.address + 4 ≤ b.address ∨ b.address + 4 ≤ a.address := by
  have diff : a.address ≠ b.address := fun eq => hne (address_injective eq)
  have := aligned a
  have := aligned b
  omega

end Silmaril.Wasm.Execution.ForthEngine.Proofs
