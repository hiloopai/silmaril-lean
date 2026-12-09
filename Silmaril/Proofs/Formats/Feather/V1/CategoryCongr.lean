module

public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffersCongr
import Silmaril.Formats.Feather.V1.Metadata.Thms

public section

/-! The CATEGORY-profile metadata reader depends only on the contents of the
metadata bytes, so two framings of the same input give the same result. -/

namespace Silmaril.Proofs.Formats.Feather.V1.CategoryCongr

open Silmaril Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.Category
open Silmaril.Proofs.Formats.Feather.V1.FlatBuffersCongr

section
variable {a b : KBytes} (ha : a.wf = true) (hb : b.wf = true) (h : a ≈ b)
include ha hb h

theorem readCategory_congr (position : Nat) :
    readCategory a position = readCategory b position := by
  simp only [readCategory, readFBTable_congr ha hb h, reference_congr ha hb h,
    readPrimitiveArray_congr ha hb h, scalar_congr ha hb h]

theorem readTemporalTable_congr (table : FBTable) (tag : Nat) :
    readTemporalTable a table tag = readTemporalTable b table tag := by
  unfold readTemporalTable
  split <;> simp only [readTimeUnit, scalar_congr ha hb h, optionalString_congr ha hb h]

theorem readUnion_congr (table : FBTable) : readUnion a table = readUnion b table := by
  simp only [readUnion, readTaggedUnion, readCategoryUnion, readTemporalUnion,
    slot_congr ha hb h, absent_congr ha hb h, scalar_congr ha hb h, reference_congr ha hb h,
    readCategory_congr ha hb h, readFBTable_congr ha hb h, readTemporalTable_congr ha hb h]

theorem readColumnKind_congr (position : Nat) :
    readColumnKind a position = readColumnKind b position := by
  simp only [readColumnKind, readFBTable_congr ha hb h, readUnion_congr ha hb h,
    reference_congr ha hb h, optionalString_congr ha hb h, readPrimitiveArray_congr ha hb h]

theorem readColumnKinds_congr (first : Nat) :
    ∀ index count, readColumnKinds a first index count = readColumnKinds b first index count
  | _, 0 => rfl
  | index, count + 1 => by
    simp only [readColumnKinds, target_congr ha hb h, readColumnKind_congr ha hb h,
      readColumnKinds_congr first (index + 1) count]

end

/-- Metadata reading is invariant under content-equivalent metadata bytes,
even when the full-file KBytes trees differ. -/
theorem readMetadata_content {input input' : KBytes}
    (framing : LegacyFraming input) (framing' : LegacyFraming input')
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    readMetadata framing = readMetadata framing' := by
  have ha := framing.metadataWf
  have hb := framing'.metadataWf
  simp only [readMetadata, target_congr ha hb same, readFBTable_congr ha hb same,
    signedScalar_congr ha hb same, vector_congr ha hb same, optionalString_congr ha hb same,
    readColumnKinds_congr ha hb same]

/-- Two framings of the same input give the same metadata reading. -/
theorem readMetadata_framing {input : KBytes} (framing framing' : LegacyFraming input) :
    readMetadata framing = readMetadata framing' := by
  have same : framing.metadataBytes ≈ framing'.metadataBytes :=
    (Metadata.LegacyFraming.layout_unique framing framing').2.2
  have ha := framing.metadataWf
  have hb := framing'.metadataWf
  simp only [readMetadata, target_congr ha hb same, readFBTable_congr ha hb same,
    signedScalar_congr ha hb same, vector_congr ha hb same, optionalString_congr ha hb same,
    readColumnKinds_congr ha hb same]

end Silmaril.Proofs.Formats.Feather.V1.CategoryCongr
