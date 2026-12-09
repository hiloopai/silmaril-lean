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

/-- Every mixed witness of the fixture, for any table, has codec
`uncompressed` at its second block. -/
theorem second_uncompressed {table : AbstractTable} {codecs : List BodyCodec}
    (wire : WholeWire {} mixed table codecs) : codecs[1]? = some .uncompressed :=
  Proofs.Formats.Feather.V2.MixedFixture.second_uncompressed wire

/-- Any per-record policy that denies `uncompressed` excludes the fixture,
whatever the table. -/
theorem denying_uncompressed_excludes {allowed : BodyCodec → Bool}
    (deny : allowed .uncompressed = false) (table : AbstractTable) :
    ¬ RelWith allowed {} mixed table := fun rel => by
  have := Proofs.Formats.Feather.V2.MixedFixture.allowed_uncompressed rel
  rw [deny] at this
  exact Bool.false_ne_true this

/-- A policy that admits only LZ4_FRAME records excludes the fixture. -/
example (table : AbstractTable) :
    ¬ RelWith (fun codec => codec == .lz4Frame) {} mixed table :=
  denying_uncompressed_excludes rfl table

/-- A policy that denies only ZSTD admits the fixture with its table. -/
theorem noZstd_admits : RelWith (fun codec => codec != .zstd) {} mixed expected :=
  ⟨_, mixed_wire, by decide⟩

end Silmaril.Formats.Feather.V2.Mixed.Examples
