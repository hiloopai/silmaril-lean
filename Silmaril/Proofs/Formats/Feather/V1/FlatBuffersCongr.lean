module

public import Silmaril.Formats.Feather.V1.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Equiv.Thms

public section

/-! The V1 FlatBuffers readers depend only on the contents of well-formed
`KBytes`: on two trees with the same bytes (`≈`) they return the same result.
They read through `readLE`, `len` and, in `stringAt`, a `slice` that is
in range once its check has passed. -/

namespace Silmaril.Proofs.Formats.Feather.V1.FlatBuffersCongr

open Silmaril Silmaril.Formats.Feather.V1

variable {a b : KBytes} (ha : a.wf = true) (hb : b.wf = true) (h : a ≈ b)

include ha hb h

theorem len_eq : a.len = b.len := KBytes.len_eq_of_equiv ha hb h

theorem uint_congr (offset width : Nat) : uint a offset width = uint b offset width := by
  simp only [uint, KBytes.readLE_congr ha hb h]

theorem target_congr (offset : Nat) : target a offset = target b offset := by
  simp only [target, uint_congr ha hb h, len_eq ha hb h]

theorem readFBTable_congr (start : Nat) : readFBTable a start = readFBTable b start := by
  simp only [readFBTable, uint_congr ha hb h, len_eq ha hb h]

theorem slot_congr (table : FBTable) (index width : Nat) :
    slot a table index width = slot b table index width := by
  simp only [slot, uint_congr ha hb h]

theorem scalar_congr (table : FBTable) (index width : Nat) :
    scalar a table index width = scalar b table index width := by
  simp only [scalar, slot_congr ha hb h, uint_congr ha hb h]

theorem signedScalar_congr (table : FBTable) (index width : Nat) :
    signedScalar a table index width = signedScalar b table index width := by
  simp only [signedScalar, signedNat, slot_congr ha hb h, uint_congr ha hb h]

theorem absent_congr (table : FBTable) (index : Nat) :
    absent a table index = absent b table index := by
  simp only [absent, slot_congr ha hb h]

theorem reference_congr (table : FBTable) (index : Nat) :
    reference a table index = reference b table index := by
  simp only [reference, slot_congr ha hb h, target_congr ha hb h]

theorem slice_toByteArray_congr {offset width : Nat} (range : offset + width ≤ a.len) :
    (a.slice offset width).toByteArray = (b.slice offset width).toByteArray :=
  KBytes.toByteArray_eq_iff.mpr (KBytes.slice_congr ha hb h range)

theorem stringAt_congr (position : Nat) : stringAt a position = stringAt b position := by
  unfold stringAt
  rw [uint_congr ha hb h, len_eq ha hb h]
  cases uint b position 4 with
  | error _ => rfl
  | ok count =>
    simp only [bind, Except.bind]
    by_cases range : (position % 4 = 0 && position + 4 + count < b.len) = true
    · simp only [check, range, ite_true, uint_congr ha hb h]
      have inside : position + 4 + count ≤ a.len := by
        rw [len_eq ha hb h]; simp at range; omega
      rw [slice_toByteArray_congr ha hb h inside]
    · simp only [check, range]
      rfl

theorem optionalString_congr (table : FBTable) (index : Nat) :
    optionalString a table index = optionalString b table index := by
  simp only [optionalString, reference_congr ha hb h, stringAt_congr ha hb h]

theorem vector_congr (table : FBTable) (index stride : Nat) :
    vector a table index stride = vector b table index stride := by
  simp only [vector, reference_congr ha hb h, uint_congr ha hb h, len_eq ha hb h]

theorem readPrimitiveArray_congr (position : Nat) :
    readPrimitiveArray a position = readPrimitiveArray b position := by
  simp only [readPrimitiveArray, readFBTable_congr ha hb h, scalar_congr ha hb h,
    signedScalar_congr ha hb h]

theorem readColumn_congr (position : Nat) : readColumn a position = readColumn b position := by
  simp only [readColumn, readFBTable_congr ha hb h, absent_congr ha hb h,
    reference_congr ha hb h, optionalString_congr ha hb h, readPrimitiveArray_congr ha hb h]

theorem readColumns_congr (first : Nat) :
    ∀ index count, readColumns a first index count = readColumns b first index count
  | _, 0 => rfl
  | index, count + 1 => by
    simp only [readColumns, target_congr ha hb h, readColumn_congr ha hb h,
      readColumns_congr first (index + 1) count]

omit ha hb h in
/-- Metadata reading is invariant under content-equivalent metadata bytes, even
when the surrounding full-file KBytes trees differ. -/
theorem readTableMetadata_content {input input' : KBytes} (framing : LegacyFraming input)
    (framing' : LegacyFraming input')
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    readTableMetadata framing = readTableMetadata framing' := by
  have ha := framing.metadataWf
  have hb := framing'.metadataWf
  simp only [readTableMetadata, target_congr ha hb same, readFBTable_congr ha hb same,
    signedScalar_congr ha hb same, vector_congr ha hb same, optionalString_congr ha hb same,
    readColumns_congr ha hb same]


omit ha hb h in
/-- Same-input compatibility name for the content-congruence theorem. -/
theorem readTableMetadata_framing {input : KBytes} (framing framing' : LegacyFraming input)
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    readTableMetadata framing = readTableMetadata framing' :=
  readTableMetadata_content framing framing' same

end Silmaril.Proofs.Formats.Feather.V1.FlatBuffersCongr
