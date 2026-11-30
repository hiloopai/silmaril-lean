
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Silmaril.Formats.Cbor

private def recordTree (r : TranslationRecord.Record) : Shallow Wire.Cid :=
  TranslationRecord.Shape.record.encode r

-- Check the actual bytes by reducing only the canonical model's encoder.
private theorem encode_exact (r : TranslationRecord.Record) (wire : ByteArray)
    (noLinks : Drisl.links (Wire.toOrdered (recordTree r)) = [])
    (bounded : (Wire.canonicalModel (recordTree r)).Encodable)
    (ordered : Drisl.canonicalMaps (Wire.canonicalModel (recordTree r)) = true)
    (bytes : (Wire.canonicalModel (recordTree r)).encode.toByteArray = wire) :
    TranslationRecord.wireEncode? r = some wire := by
  have valid : ∀ link ∈ Drisl.links (Wire.toOrdered (recordTree r)), Wire.ValidLink link := by
    simp [noLinks]
  have parsed := (Wire.canonical_roundtrip (recordTree r) valid bounded ordered).2
  rw [bytes] at parsed
  exact Wire.renderBounded_of_parse parsed

-- BEGIN REGRESSIONS

-- Exercise the v1 wire checker with valid encodings of invalid proposals.
private def wireRejects (r : TranslationRecord.Record) : Prop :=
  ∃ wire, TranslationRecord.wireEncode? r = some wire ∧
    TranslationRecord.checkWire checker0 manifest0 wire = none

private theorem wire_rejects_of (r : TranslationRecord.Record) (wire : ByteArray)
    (encoded : TranslationRecord.wireEncode? r = some wire)
    (bad : TranslationRecord.check checker0 manifest0 r = false) : wireRejects r := by
  refine ⟨wire, encoded, ?_⟩
  simp [TranslationRecord.checkWire, TranslationRecord.wire_roundtrip encoded, bad]

private def wireOf (r : TranslationRecord.Record) : ByteArray :=
  (Wire.canonicalModel (recordTree r)).encode.toByteArray

private def dropsRequired : TranslationRecord.Record := { record0 with rows := record0.rows.drop 1 }
private def duplicate : TranslationRecord.Record := { record0 with rows := record0.rows ++ record0.rows }
private def changeDecl (edit : WireDecl → WireDecl) : TranslationRecord.Record :=
  { record0 with rows := record0.rows.map fun r => { r with decl := edit r.decl } }
private def changedCoordinate : TranslationRecord.Record :=
  changeDecl fun d => { d with extent := { d.extent with fileOffset := d.extent.fileOffset + 1 } }
private def changedBytes : TranslationRecord.Record :=
  changeDecl fun d => { d with sourceBytes := d.sourceBytes.map (· ^^^ 1) }
private def changedArtifact : TranslationRecord.Record :=
  { record0 with provenance := provenance plan.name artifact1 }

private theorem rejects_omission : wireRejects dropsRequired :=
  wire_rejects_of _ (wireOf dropsRequired)
    (encode_exact _ _ rfl (@of_decide_eq_true _ (Wire.Bounds.value _) rfl) rfl rfl) (by decide +kernel)
private theorem rejects_duplicate : wireRejects duplicate :=
  wire_rejects_of _ (wireOf duplicate)
    (encode_exact _ _ rfl (@of_decide_eq_true _ (Wire.Bounds.value _) rfl) rfl rfl) (by decide +kernel)
private theorem rejects_coordinate : wireRejects changedCoordinate :=
  wire_rejects_of _ (wireOf changedCoordinate)
    (encode_exact _ _ rfl (@of_decide_eq_true _ (Wire.Bounds.value _) rfl) rfl rfl) (by decide +kernel)
private theorem rejects_bytes : wireRejects changedBytes :=
  wire_rejects_of _ (wireOf changedBytes)
    (encode_exact _ _ rfl (@of_decide_eq_true _ (Wire.Bounds.value _) rfl) rfl rfl) (by decide +kernel)
private theorem rejects_artifact : wireRejects changedArtifact :=
  wire_rejects_of _ (wireOf changedArtifact)
    (encode_exact _ _ rfl (@of_decide_eq_true _ (Wire.Bounds.value _) rfl) rfl rfl) (by decide +kernel)

-- Keep the bytes, coordinates, profile and target reference and corrupt only the IR.
private def tamperedGet : OfferedRow :=
  ⟨offer0_1.row, offer0_1.receipt, .translated slice0_1.extent (.result .loadLE)⟩

private theorem rejects_tampered_ir :
    TranslationRecord.checkWire
      (checker artifact0 entries0 [offer0_0, tamperedGet, offer0_2, offer0_3])
      manifest0 wire0 = none := by
  rw [TranslationRecord.checkWire, decoded0]
  decide +kernel

-- A present supported row may not disappear from the accepted DASL scope.
private def abstaining : Build :=
  { build0 with rows := ⟨offer0_0.row, offer0_0.receipt,
    .unsupported slice0_0.extent "producer abstained"⟩ :: build0.rows.drop 1 }

private theorem rejects_downgrade :
    abstaining.check plan = true ∧
      TranslationRecord.check checker0 manifest0 (record plan.name abstaining) = false := by
  decide +kernel

theorem rejects_false_absence :
    ({ offer0_0 with outcome := .missing } : OfferedRow).check artifact0 = false := by
  decide +kernel

theorem checks_o2_missing :
    receipt1_1.slice = none ∧ receipt1_2.slice = none := ⟨rfl, rfl⟩

theorem rejects_duplicate_build :
    ({ bundle with builds := bundle.builds ++ [build0] } : Bundle).check plan inventory = false := by
  decide +kernel

theorem rejects_defining_section_change :
    (⟨offer0_0.row, offer0_0.receipt,
      .translated { slice0_0.extent with sectionIndex := slice0_0.extent.sectionIndex + 1 } body0_0⟩ :
      OfferedRow).check artifact0 = false := by
  decide +kernel

theorem checks_o0_buffer_abstentions :
    checkBody .readBE32 slice2_1 (BufferLeaf.IR.recipe .get4) = false ∧
      checkBody .writeBE32 slice2_2 (BufferLeaf.IR.recipe .put4) = false := by
  decide +kernel

theorem checks_o0_register_prologues :
    Ext.decode slice2_0.bytes = some (.push .rbp, 1) ∧
      Ext.decode slice2_3.bytes = some (.push .rbp, 1) := by
  decide +kernel

open Silmaril.Semantics.TranslationCeiling (SoundOn)

def threadsafe : WireDecl :=
  (⟨⟨⟨"sqlite.threadsafe", .registers, .sysv64, .returnSlot⟩, "sqlite3_threadsafe"⟩,
    slice0_0, .straight⟩ : Entry).decl artifact0.kind

def threadsafeProfile : SetRel Unit RegisterBody :=
  {p | resolve build0.rows threadsafe.kind threadsafe.targetRef = some p.2}

def threadsafeSyntax : SetRel Unit RegisterBody :=
  {p | Relates artifact0 entries0 threadsafe p.2}

def threadsafeCeiling : SetRel Unit RegisterBody :=
  {p | Observes artifact0 entries0 threadsafe p.2}

theorem threadsafe_soundOn : SoundOn threadsafeProfile threadsafeCeiling threadsafeSyntax :=
  fun pair admitted => @relates_runtime artifact0 entries0 threadsafe pair.2 admitted.2

theorem threadsafe_replayed : ((), body0_0) ∈ threadsafeProfile ⊓ threadsafeSyntax := by
  have ready := syntax0.ready (row := ⟨threadsafe, ["register-straight/v1"], ["return-slot"], .candidate⟩)
    (by decide +kernel)
  exact ⟨rfl, ready.2.2⟩

#print axioms bundleSyntax
#print axioms syntax0
#print axioms firstReturn0
#print axioms rejects_tampered_ir
#print axioms threadsafe_soundOn
#print axioms threadsafe_replayed
