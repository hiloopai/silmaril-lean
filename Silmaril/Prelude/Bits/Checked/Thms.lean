module

public import Silmaril.Prelude.Bits.Checked.Defs
public import Silmaril.Prelude.Bits.Thms
import Silmaril.Proofs.Prelude.Bits.Checked

/-! # Checked offsets, boundaries, and canonical structural inverses -/

@[expose] public section
namespace Silmaril.KBits

/-- Successful checked flattening certifies byte caches and preserves every packed leaf. -/
theorem ofKBytes?_eq_some_iff {bytes : KBytes} {bits : KBits} :
    ofKBytes? bytes = some bits ↔ bytes.wf = true ∧ ofKBytes bytes = bits := by
  simp [ofKBytes?]

theorem wf_ofKBytes? {bytes : KBytes} {bits : KBits} (h : ofKBytes? bytes = some bits) :
    bits.wf = true := by
  obtain ⟨hw, rfl⟩ := ofKBytes?_eq_some_iff.mp h
  rw [wf_ofKBytes, hw]

/-- A one-bit packed read observed as `Bool` agrees with the standard view. -/
theorem get?_eq (t : KBits) (ht : t.wf = true) (i : Nat) : t.get? i = t.toList[i]? :=
  Proofs.Prelude.Bits.Checked.get?_eq t ht i

@[simp] theorem get?_eof (t : KBits) : t.get? t.len = none := by simp [get?]

theorem read?_eq_some_iff {t : KBits} {off width value : Nat} :
    t.read? off width = some value ↔ off + width ≤ t.len ∧ t.read off width = value := by
  simp [read?]

theorem slice?_eq_some_iff {t result : KBits} {off width : Nat} :
    t.slice? off width = some result ↔ off + width ≤ t.len ∧ t.slice off width = result := by
  simp [slice?]

/-- Checked packed windows have the exact standard list view. -/
theorem toList_read? (t : KBits) (ht : t.wf = true) (off width : Nat) :
    (t.read? off width).map (Packed.toList width) =
      if off + width ≤ t.len then some ((t.toList.drop off).take width) else none := by
  unfold read?; split
  · simp only [Option.map_some, toList_read t off width ht ‹_›]
  · rfl

/-- Checked slices have the exact standard list view. -/
theorem toList_slice? (t : KBits) (ht : t.wf = true) (off width : Nat) :
    (t.slice? off width).map toList =
      if off + width ≤ t.len then some ((t.toList.drop off).take width) else none := by
  unfold slice?; split
  · simp only [Option.map_some, toList_slice t off width ht ‹_›]
  · rfl

/-- EOF is a valid empty-window boundary. -/
@[simp] theorem read?_eof (t : KBits) : t.read? t.len 0 = some (t.read t.len 0) := by
  simp [read?]

@[simp] theorem slice?_eof (t : KBits) : t.slice? t.len 0 = some (t.slice t.len 0) := by
  simp [slice?]

/-- Nested windows add their offsets, including unaligned and zero-width windows. -/
theorem toList_slice_slice (t : KBits) (ht : t.wf = true) {off w i k : Nat}
    (h : off + w ≤ t.len) (hi : i + k ≤ w) :
    ((t.slice off w).slice i k).toList = (t.slice (off + i) k).toList :=
  Proofs.Prelude.Bits.Checked.toList_slice_slice t ht h hi

/-- A structural inverse for a canonical packed leaf. Arbitrary ropes and leaves
with ignored garbage have only the semantic equality laws in `Bits.Thms`. -/
theorem ofList_toList_leaf {n v : Nat} (h : Packed.Canonical n v) :
    ofList (leaf n v).toList = leaf n v := by
  simp only [ofList, toList, Packed.toList, List.length_map, List.length_range]
  exact congrArg (leaf n) (Proofs.Prelude.Bits.Checked.packed_ofList_toList h)

end Silmaril.KBits
