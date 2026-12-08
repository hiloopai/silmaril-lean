module

public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.MixedFixture

public section

/-! The spliced LZ4/uncompressed fixture: inside the per-record policy and
outside the join of the homogeneous points. All statements are kernel
theorems. -/

namespace Silmaril.Formats.Feather.V2.Mixed.Examples

open Silmaril Silmaril.Formats.Feather.V2.Mixed.Fixture

/-- The checker reads both batches in order, with codecs
`[lz4Frame, uncompressed]`. -/
theorem mixed_read : readAsExpected (readFile {} mixed) = true :=
  Proofs.Formats.Feather.V2.MixedFixture.read

theorem mixed_wire : Nonempty (WholeWire {} mixed expected [.lz4Frame, .uncompressed]) := by
  have h := mixed_read
  unfold readAsExpected at h
  split at h
  · rename_i table codecs hRead
    simp only [decide_eq_true_eq] at h
    obtain ⟨hTable, hCodecs⟩ := h
    have wire := readFile_sound hRead
    rw [hTable, hCodecs] at wire
    exact wire
  · exact absurd h Bool.false_ne_true

theorem mixed_rel : Rel {} mixed expected :=
  ⟨_, mixed_wire, fun _ _ => rfl⟩

/-- No table makes the fixture a member of any homogeneous point: record 0
fails the uncompressed and Zstd record witnesses, and record 1 fails the LZ4
witness. -/
theorem mixed_not_join (table : AbstractTable) : ¬ HomogeneousJoin {} mixed table := by
  rintro (h | h | h)
  · exact Proofs.Formats.Feather.V2.MixedFixture.not_plain table h
  · exact Proofs.Formats.Feather.V2.MixedFixture.not_lz4 table h
  · exact Proofs.Formats.Feather.V2.MixedFixture.not_zstd table h

/-- The per-record policy is strictly larger than the join of the homogeneous
points. -/
theorem join_lt : (∀ input table, HomogeneousJoin {} input table → Rel {} input table) ∧
    ∃ input table, Rel {} input table ∧ ¬ HomogeneousJoin {} input table :=
  ⟨fun _ _ => join_le, mixed, expected, mixed_rel, mixed_not_join expected⟩

/-- Some mixed witness for the fixture lists `uncompressed` among its codecs.
This statement is about one witness. It does not show that a policy excluding
`uncompressed` excludes the fixture. -/
theorem mixed_wire_codecs : ∃ codecs, Nonempty (WholeWire {} mixed expected codecs) ∧
    BodyCodec.uncompressed ∈ codecs :=
  ⟨_, mixed_wire, .tail _ (.head _)⟩

end Silmaril.Formats.Feather.V2.Mixed.Examples
