module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Defs
import Silmaril.Proofs.Formats.Feather.V2.Mixed
import Silmaril.Proofs.Formats.Feather.V2.Lz4
import Silmaril.Proofs.Formats.Feather.V2.Zstd
import Silmaril.Proofs.Formats.Feather.V2.MixedCollection
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V2.MixedCollectionChecked

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Proofs.Formats.Feather.V2.Lz4 (bind_ok mapError_ok)
open Silmaril.Formats.Arrow.BodyCompression (readBodyCodec readMetadataWith_lz4
  readMetadataWith_zstd readBodyCodec_of_metadata readBodyCodec_of_plain)

theorem readSlot_ok {ipc : Silmaril.Formats.Arrow.Limits} {input : KBytes} {block : FileBlock}
    {slot : Option Nat} :
    readSlot ipc input block = .ok slot ↔ ∃ size,
      readEnvelope ipc input block.offset = .ok (.metadata size) ∧
        readBodyCodec ipc (input.slice (block.offset + 8) size) = .ok slot := by
  unfold readSlot
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]
  · rename_i size h
    simp only [h, Except.ok.injEq, Envelope.metadata.injEq, exists_eq_left']
    cases readBodyCodec ipc (input.slice (block.offset + 8) size) <;> simp [Except.mapError]

theorem lookup_map {collection : List CheckedRecordCodec} {codec : Nat} :
    lookupRecord (collection.map (·.record)) codec =
      (lookupChecked collection codec).map (·.record) := by
  simp [lookupRecord, lookupChecked, List.find?_map, Function.comp_def]

/-! ## Soundness -/

theorem readRecordWith_sound {collection : List CheckedRecordCodec}
    (sound : ∀ checked ∈ collection, checked.Sound) {observation : ObservationLimits}
    {input : KBytes} {index : Index input} {ordinal : Nat} {block : FileBlock}
    (member : block ∈ index.footer.blocks) {rows : List Row} {slot : Option Nat}
    (read : readRecordWith collection observation index ordinal block member = .ok (rows, slot)) :
    BlockWireWith (collection.map (·.record)) observation input (index.schemaEnd - 16)
      index.footer.fields block rows slot := by
  unfold readRecordWith at read
  cases hs : readSlot observation.ipc input block with
  | error e => simp [hs, Except.mapError, bind, Except.bind] at read
  | ok found =>
    simp only [hs, Except.mapError, bind, Except.bind] at read
    cases found with
    | none =>
      cases hp : readPlain observation index block member with
      | error e => simp [hp] at read
      | ok plainRows =>
        simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        exact .plain (Mixed.plainRecord_of_read member hp)
    | some codec =>
      cases hl : lookupChecked collection codec with
      | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at read
      | some checked =>
        cases hr : checked.read input (index.schemaEnd - 16) index.footer.fields block with
        | error e => simp [hl, hr] at read
        | ok codecRows =>
          simp only [hl, hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          have member' : checked ∈ collection := List.mem_of_find?_eq_some hl
          exact .coded (by rw [lookup_map, hl]; rfl)
            (sound checked member' _ _ _ _ _ index.span.source hr)

theorem readRecordsWith_sound {collection : List CheckedRecordCodec}
    (sound : ∀ checked ∈ collection, checked.Sound) {observation : ObservationLimits}
    {input : KBytes} {index : Index input} :
    ∀ {ordinal : Nat} {blocks : List {block // block ∈ index.footer.blocks}}
      {batches : List (List Row)} {slots : List (Option Nat)},
      readRecordsWith collection observation index ordinal blocks = .ok (batches, slots) →
      RecordsWireWith (collection.map (·.record)) observation input (index.schemaEnd - 16)
        index.footer.fields (blocks.map (·.val)) batches slots := by
  intro ordinal blocks
  induction blocks generalizing ordinal with
  | nil =>
    intro batches slots read
    simp only [readRecordsWith, Except.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    exact .nil
  | cons block blocks ih =>
    intro batches slots read
    simp only [readRecordsWith, bind_ok] at read
    obtain ⟨⟨rows, slot⟩, hRecord, ⟨rest, restSlots⟩, hRest, hResult⟩ := read
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hResult
    obtain ⟨rfl, rfl⟩ := hResult
    exact .cons (readRecordWith_sound sound block.property hRecord) (ih hRest)

theorem readFileWith_sound {collection : List CheckedRecordCodec}
    (sound : ∀ checked ∈ collection, checked.Sound) {observation : ObservationLimits}
    {input : KBytes} {table : AbstractTable} {slots : List (Option Nat)}
    (read : readFileWith collection observation input = .ok (table, slots)) :
    Nonempty (WholeWireWith (collection.map (·.record)) observation input table slots) := by
  simp only [readFileWith, bind_ok, mapError_ok] at read
  obtain ⟨index, hIndex, ⟨batches, found⟩, hRecords, hTable⟩ := read
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTable
  obtain ⟨rfl, rfl⟩ := hTable
  obtain ⟨hSpan, hFooter, hEnvelope, hEnd, message, hMessage, hHeader, hBodyLength, hEos⟩ :=
    readIndex_exact hIndex
  let schema : SchemaWire observation.ipc input :=
    ⟨index.schemaEnd - 16, index.footer.fields, hEnvelope,
      ⟨message, hMessage, hHeader, hBodyLength⟩⟩
  have fits : BlocksFit index.span.start (16 + schema.size) index.footer.blocks := by
    show BlocksFit index.span.start (16 + (index.schemaEnd - 16)) index.footer.blocks
    rw [← hEnd]; exact index.fits
  have records := readRecordsWith_sound sound hRecords
  rw [List.attach_map_subtype_val] at records
  exact ⟨⟨index.span, index.footer, schema, hFooter, hSpan, rfl, fits, hEos, records, rfl⟩⟩

/-! ## The default checked codecs -/

theorem lz4Checked_sound (limits : Mixed.Limits) : (lz4Checked limits).Sound := by
  intro input schemaSize fields block rows source read
  simp only [lz4Checked] at read
  exact MixedCollection.lz4Record_iff.1
    (Lz4.readRecord_sound source (mapError_ok.1 read))

theorem zstdChecked_sound (limits : Mixed.Limits) : (zstdChecked limits).Sound := by
  intro input schemaSize fields block rows _ read
  simp only [zstdChecked] at read
  exact Zstd.readRecord_sound (Proofs.Formats.Feather.V2.Zstd.mapError_ok.1 read)

theorem standardChecked_sound (limits : Mixed.Limits) :
    ∀ checked ∈ standardChecked limits, checked.Sound := by
  intro checked member
  simp only [standardChecked, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact lz4Checked_sound limits
  · exact zstdChecked_sound limits

theorem standardChecked_records (limits : Mixed.Limits) :
    (standardChecked limits).map (·.record) = standardRecordCodecs limits := rfl

private theorem lookup_standard (limits : Mixed.Limits) (codec : Nat) :
    lookupChecked (standardChecked limits) codec =
      if codec = 0 then some (lz4Checked limits)
      else if codec = 1 then some (zstdChecked limits) else none := by
  rcases codec with _ | _ | codec <;>
    simp [lookupChecked, standardChecked, lz4Checked, zstdChecked, lz4Record, zstdRecord,
      RecordCodec.ofEntry, BodyCompression.lz4Entry]

/-! ## Agreement with `Mixed.readFile` on the default collection -/

private theorem slot_of_plain {limits : ObservationLimits} {input : KBytes}
    {index : Index input} {block : FileBlock} {member : block ∈ index.footer.blocks}
    {rows : List Row} (read : readPlain limits index block member = .ok rows) :
    readSlot limits.ipc input block = .ok none := by
  obtain ⟨w⟩ := Mixed.plainRecord_of_read member read
  exact readSlot_ok.2 ⟨_, w.envelope, readBodyCodec_of_plain w.metadataRead⟩

private theorem slot_of_lz4 {limits : Mixed.Limits} {input : KBytes} (source : input.wf = true)
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (read : Lz4.readRecord limits.lz4 input fields block = .ok rows) :
    readSlot limits.observation.ipc input block = .ok (some 0) := by
  obtain ⟨w⟩ := Lz4.readRecord_sound source read
  exact readSlot_ok.2 ⟨_, w.envelope,
    readBodyCodec_of_metadata (readMetadataWith_lz4 ▸ w.metadataRead)⟩

private theorem slot_of_zstd {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (read : Zstd.readRecord limits.zstdBatch input schemaSize fields block = .ok rows) :
    readSlot limits.observation.ipc input block = .ok (some 1) := by
  obtain ⟨w⟩ := Zstd.readRecord_sound read
  have metadata := w.batch.metadataExact
  rw [← readMetadataWith_zstd] at metadata
  exact readSlot_ok.2 ⟨_, w.envelope, readBodyCodec_of_metadata metadata⟩

theorem readRecordWith_standard_iff {limits : Mixed.Limits} {input : KBytes}
    {index : Index input} {ordinal : Nat} {block : FileBlock}
    {member : block ∈ index.footer.blocks} {rows : List Row} {slot : Option Nat} :
    readRecordWith (standardChecked limits) limits.observation index ordinal block member =
        .ok (rows, slot) ↔
      ∃ codec, Mixed.readRecord limits index ordinal block member = .ok (rows, codec) ∧
        codec.slot = slot := by
  have source := index.span.source
  constructor
  · intro read
    unfold readRecordWith at read
    cases hs : readSlot limits.observation.ipc input block with
    | error e => simp [hs, Except.mapError, bind, Except.bind] at read
    | ok found =>
      simp only [hs, Except.mapError, bind, Except.bind] at read
      cases found with
      | none =>
        cases hp : readPlain limits.observation index block member with
        | error e => simp [hp] at read
        | ok plainRows =>
          simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          exact ⟨.uncompressed, by simp [Mixed.readRecord, hp], rfl⟩
      | some codec =>
        have notPlain : ∀ r, readPlain limits.observation index block member ≠ .ok r := by
          intro r hp
          rw [slot_of_plain hp] at hs
          cases hs
        dsimp only at read
        rw [lookup_standard] at read
        by_cases c0 : codec = 0
        · subst c0
          cases hr : Lz4.readRecord limits.lz4 input index.footer.fields block with
          | error e => simp [lz4Checked, hr, Except.mapError] at read
          | ok lz4Rows =>
            simp [lz4Checked, hr, Except.mapError, pure, Except.pure] at read
            obtain ⟨rfl, rfl⟩ := read
            refine ⟨.lz4Frame, ?_, rfl⟩
            unfold Mixed.readRecord
            cases hp : readPlain limits.observation index block member with
            | ok r => exact absurd hp (notPlain r)
            | error e => simp [hr]
        · by_cases c1 : codec = 1
          · subst c1
            cases hr : Zstd.readRecord limits.zstdBatch input (index.schemaEnd - 16)
                index.footer.fields block with
            | error e => simp [zstdChecked, hr, Except.mapError] at read
            | ok zstdRows =>
              simp [zstdChecked, hr, Except.mapError, pure, Except.pure] at read
              obtain ⟨rfl, rfl⟩ := read
              refine ⟨.zstd, ?_, rfl⟩
              unfold Mixed.readRecord
              cases hp : readPlain limits.observation index block member with
              | ok r => exact absurd hp (notPlain r)
              | error e =>
                cases hl : Lz4.readRecord limits.lz4 input index.footer.fields block with
                | ok r =>
                  rw [slot_of_lz4 source hl] at hs
                  cases hs
                | error e' => simp [hr]
          · simp [c0, c1, throw, throwThe, MonadExceptOf.throw] at read
  · rintro ⟨codec, read, rfl⟩
    unfold Mixed.readRecord at read
    split at read
    · rename_i plainRows hp
      cases read
      simp [readRecordWith, slot_of_plain hp, hp, Except.mapError, bind, Except.bind, pure,
        Except.pure, BodyCodec.slot]
    split at read
    · rename_i lz4Rows hl
      cases read
      simp [readRecordWith, slot_of_lz4 source hl, lookup_standard, lz4Checked, hl,
        Except.mapError, bind, Except.bind, pure, Except.pure, BodyCodec.slot]
    split at read
    · rename_i zstdRows hz
      cases read
      simp [readRecordWith, slot_of_zstd hz, lookup_standard, zstdChecked, hz,
        Except.mapError, bind, Except.bind, pure, Except.pure, BodyCodec.slot]
    · contradiction

theorem readRecordsWith_standard_iff {limits : Mixed.Limits} {input : KBytes}
    {index : Index input} :
    ∀ {ordinal : Nat} {blocks : List {block // block ∈ index.footer.blocks}}
      {batches : List (List Row)} {slots : List (Option Nat)},
      readRecordsWith (standardChecked limits) limits.observation index ordinal blocks =
          .ok (batches, slots) ↔
        ∃ codecs, Mixed.readRecords limits index ordinal blocks = .ok (batches, codecs) ∧
          codecs.map BodyCodec.slot = slots := by
  intro ordinal blocks
  induction blocks generalizing ordinal with
  | nil =>
    intro batches slots
    simp only [readRecordsWith, Mixed.readRecords, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨codecs, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | cons block blocks ih =>
    intro batches slots
    simp only [readRecordsWith, Mixed.readRecords, bind_ok]
    constructor
    · rintro ⟨⟨rows, slot⟩, hRecord, ⟨rest, restSlots⟩, hRest, hResult⟩
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hResult
      obtain ⟨rfl, rfl⟩ := hResult
      obtain ⟨codec, hOld, rfl⟩ := readRecordWith_standard_iff.1 hRecord
      obtain ⟨codecs, hOlds, rfl⟩ := (ih).1 hRest
      exact ⟨codec :: codecs, ⟨(rows, codec), hOld, (rest, codecs), hOlds, rfl⟩, rfl⟩
    · rintro ⟨codecs, ⟨⟨rows, codec⟩, hOld, ⟨rest, restCodecs⟩, hOlds, hResult⟩, hSlots⟩
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hResult
      obtain ⟨rfl, rfl⟩ := hResult
      subst hSlots
      refine ⟨(rows, codec.slot), readRecordWith_standard_iff.2 ⟨codec, hOld, rfl⟩,
        (rest, restCodecs.map BodyCodec.slot), (ih).2 ⟨restCodecs, hOlds, rfl⟩, ?_⟩
      rfl

/-- On the default collection, the dispatching reader and `Mixed.readFile`
succeed together, with the same table and corresponding codecs. -/
theorem readFileWith_standard_iff {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)} :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) ↔
      ∃ codecs, Mixed.readFile limits input = .ok (table, codecs) ∧
        codecs.map BodyCodec.slot = slots := by
  simp only [readFileWith, Mixed.readFile, bind_ok, mapError_ok]
  constructor
  · rintro ⟨index, hIndex, ⟨batches, found⟩, hRecords, hTable⟩
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTable
    obtain ⟨rfl, rfl⟩ := hTable
    obtain ⟨codecs, hOld, rfl⟩ := readRecordsWith_standard_iff.1 hRecords
    exact ⟨codecs, ⟨index, hIndex, _, hOld, rfl⟩, rfl⟩
  · rintro ⟨codecs, ⟨index, hIndex, ⟨batches, found⟩, hOld, hTable⟩, rfl⟩
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTable
    obtain ⟨rfl, rfl⟩ := hTable
    exact ⟨index, hIndex, _, readRecordsWith_standard_iff.2 ⟨_, hOld, rfl⟩, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.MixedCollectionChecked
