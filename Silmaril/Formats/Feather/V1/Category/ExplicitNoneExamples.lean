module

public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Category.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms

@[expose] public section

/-! `tests/formats/feather-v1/explicit-none.feather` (256 bytes) holds the same
two-column INT32 table as `two-int32.feather`. Its column data are that
PyArrow fixture's bytes 8–23. Its metadata (224 bytes at 24) was built by
`scripts/feather-v1-oracle/explicit_none.py` with the reference `flatbuffers`
Python builder and `ForceDefaults(True)`, so each `Column` stores
`metadata_type = NONE` (0) explicitly and leaves `metadata` absent. PyArrow
26.0.1 reopens it as the original table. -/

namespace Silmaril.Formats.Feather.V1.Category.ExplicitNoneExamples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/explicit-none.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 256 ∧ input.wf = true ∧ (input.slice 24 224).wf = true ∧
    (input.slice 24 224).toList = (input.toList.drop 24).take 224 ∧
    input.read 248 4 = 224 ∧ input.read 0 4 = magic ∧ input.read 252 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 24
    metadataLength := 224
    metadataBytes := input.slice 24 224
    minimumSize := by omega
    inputWf := wf
    metadataPositive := by decide
    metadataStartBound := by decide
    metadataBounds := by omega
    metadataDisjoint := by omega
    metadataWf := metadataWf
    metadataExact := exact
    metadataLengthWord := by rw [len]; exact word
    header := header
    footer := by rw [len]; exact footer }

def fixtureFraming : LegacyFraming fixture := frame fixture (by decide)

def expected : V2.FlatTable where
  fields := [⟨"a", true, .int32⟩, ⟨"b", true, .int32⟩]
  rows := [[some (.int32 1), some (.int32 3)], [some (.int32 2), some (.int32 4)]]

def readAsExpected : Except ProfileError (Table × List Kind × V2.FlatTable) → Bool
  | .ok (_, found, observation) => decide (found = [.plain, .plain] ∧ observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

/-- With explicit `NONE` tags, the fixture is in the CATEGORY-capable V1
relation with both columns of kind `plain`. -/
theorem fixture_wire : ∃ table columns,
    Wire fixtureFraming table [.plain, .plain] columns expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i table found observation read
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨table, readFile_sound read⟩
  · exact absurd h Bool.false_ne_true

def plainMetadataRejects : Except Error Table → Bool
  | .error _ => true
  | .ok _ => false

theorem plainMetadata_rejects :
    plainMetadataRejects (readTableMetadata fixtureFraming) = true := by
  decide +kernel

/-- The narrower PLAIN metadata relation, used by the PLAIN and INT32
subprofiles, admits only the elided tag, so this file has no witness there. -/
theorem not_plainMetadata (table : Table) : ¬ Metadata.MetadataAt fixtureFraming table := by
  intro rel
  have read := (Metadata.readTableMetadata_ok_iff _ _).mpr rel
  have h := plainMetadata_rejects
  rw [read] at h
  exact absurd h Bool.false_ne_true

end Silmaril.Formats.Feather.V1.Category.ExplicitNoneExamples
