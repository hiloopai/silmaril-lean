module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Defs
import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Body.Thms
import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Thms
import Silmaril.Formats.Arrow.Metadata.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V2.MixedCollection

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Formats.Arrow.BodyCompression (lz4Entry readBodyCodec readMetadataWith
  readMetadataWith_lz4 readMetadataWith_zstd readBodyCodec_of_metadata readBodyCodec_of_plain
  lz4_bodyWire_iff)

/-! ## The LZ4_FRAME record through the generic entry -/

theorem lz4Record_iff {limits : Mixed.Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row} :
    Nonempty (Lz4.RecordWire limits.lz4 input fields block rows) ↔
      (lz4Record limits).Wire input schemaSize fields block rows := by
  constructor
  · rintro ⟨w⟩
    exact ⟨⟨w.metadataSize, w.metadata, w.body, w.buffers, w.columns, w.envelope,
      w.metadataLength, readMetadataWith_lz4 ▸ w.metadataRead, w.bodyLength, w.bodyExact,
      w.bodySize, w.layout, w.budget, lz4_bodyWire_iff.2 w.codec, w.columnsWire, w.rowsExact⟩⟩
  · rintro ⟨w⟩
    exact ⟨⟨w.metadataSize, w.metadata, w.bodyBytes, w.buffers, w.columns, w.envelope,
      w.metadataLength, readMetadataWith_lz4 ▸ w.metadataRead, w.bodyLength, w.bodyExact,
      w.bodySize, w.layout, w.budget, lz4_bodyWire_iff.1 w.codec, w.columnsWire, w.rowsExact⟩⟩

/-! ## Named record codecs -/

theorem ofEntry_named (entry : BodyCompression.CodecEntry) (body : BodyCompression.BodyLimits)
    (observation : ObservationLimits) :
    (RecordCodec.ofEntry entry body observation).Named observation.ipc := by
  rintro input schemaSize fields block rows ⟨w⟩
  exact ⟨w.metadataSize, w.envelope, readBodyCodec_of_metadata w.metadataRead⟩

theorem zstdRecord_named (limits : Zstd.Limits) :
    (zstdRecord limits).Named limits.observation.ipc := by
  rintro input schemaSize fields block rows ⟨w⟩
  refine ⟨w.metadataSize, w.envelope, ?_⟩
  have read := w.batch.metadataExact
  rw [← readMetadataWith_zstd] at read
  exact readBodyCodec_of_metadata read

theorem standard_named (limits : Mixed.Limits) :
    ∀ record ∈ standardRecordCodecs limits, record.Named limits.observation.ipc := by
  intro record member
  simp only [standardRecordCodecs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ofEntry_named _ _ _
  · exact zstdRecord_named limits.zstdBatch

private theorem lookup_mem {collection : List RecordCodec} {codec : Nat}
    {record : RecordCodec} (found : lookupRecord collection codec = some record) :
    record ∈ collection ∧ record.codec = codec := by
  have member := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  exact ⟨member, by simpa using same⟩

/-- Over named record codecs, a block's slot is the one its record names. -/
theorem blockWireWith_slot {collection : List RecordCodec} {observation : ObservationLimits}
    (named : ∀ record ∈ collection, record.Named observation.ipc) {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {block : FileBlock} {rows : List Row}
    {slot : Option Nat}
    (wire : BlockWireWith collection observation input schemaSize fields block rows slot) :
    ∃ metadataSize, readEnvelope observation.ipc input block.offset =
        .ok (.metadata metadataSize) ∧
      readBodyCodec observation.ipc (input.slice (block.offset + 8) metadataSize) = .ok slot := by
  cases wire with
  | plain w =>
    obtain ⟨w⟩ := w
    exact ⟨w.metadataSize, w.envelope, readBodyCodec_of_plain w.metadataRead⟩
  | coded found witness =>
    obtain ⟨member, same⟩ := lookup_mem found
    obtain ⟨size, envelope, codec⟩ := named _ member _ _ _ _ _ witness
    exact ⟨size, envelope, same ▸ codec⟩

/-- Over named record codecs, a record naming an id with no record codec
has no block witness under any slot. -/
theorem blockWireWith_unsupported {collection : List RecordCodec}
    {observation : ObservationLimits}
    (named : ∀ record ∈ collection, record.Named observation.ipc) {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {block : FileBlock} {rows : List Row}
    {metadataSize codec : Nat}
    (envelope : readEnvelope observation.ipc input block.offset = .ok (.metadata metadataSize))
    (names : readBodyCodec observation.ipc (input.slice (block.offset + 8) metadataSize) =
      .ok (some codec))
    (missing : lookupRecord collection codec = none) {slot : Option Nat} :
    ¬ BlockWireWith collection observation input schemaSize fields block rows slot := by
  intro wire
  obtain ⟨size, envelope', codec'⟩ := blockWireWith_slot named wire
  rw [envelope] at envelope'
  cases envelope'
  rw [names] at codec'
  cases codec'
  cases wire with
  | coded found _ =>
    rw [found] at missing
    cases missing

private theorem records_mem {collection : List RecordCodec} {observation : ObservationLimits}
    {input : KBytes} {schemaSize : Nat} {fields : List Field} {blocks : List FileBlock}
    {observations : List (List Row)} {slots : List (Option Nat)}
    (wire : RecordsWireWith collection observation input schemaSize fields blocks observations
      slots) {block : FileBlock} (member : block ∈ blocks) :
    ∃ rows slot, BlockWireWith collection observation input schemaSize fields block rows slot := by
  induction wire with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, _, head⟩
    · exact ih member

theorem records_head {collection : List RecordCodec} {observation : ObservationLimits}
    {input : KBytes} {schemaSize : Nat} {fields : List Field} {blocks : List FileBlock}
    {observations : List (List Row)} {slot : Option Nat} {slots : List (Option Nat)}
    (wire : RecordsWireWith collection observation input schemaSize fields blocks observations
      (slot :: slots)) :
    ∃ block rows, block ∈ blocks ∧
      BlockWireWith collection observation input schemaSize fields block rows slot := by
  cases wire with
  | cons head _ => exact ⟨_, _, List.mem_cons_self .., head⟩

/-- Two collection witnesses over the same input and observation limits read
the same footer. -/
theorem footer_eq {collection collection' : List RecordCodec} {observation : ObservationLimits}
    {input : KBytes} {table table' : AbstractTable} {slots slots' : List (Option Nat)}
    (w : WholeWireWith collection observation input table slots)
    (w' : WholeWireWith collection' observation input table' slots') :
    w.footer = w'.footer := by
  have spans : w.span = w'.span := Except.ok.inj (w.footerSpan.symm.trans w'.footerSpan)
  have read := w.footerRead
  rw [spans, w'.footerRead] at read
  exact (Except.ok.inj read).symm

/-- Over named record codecs, a footer block whose record names an id with no
record codec rules out the whole-file witness. -/
theorem wholeWireWith_unsupported {collection : List RecordCodec}
    {observation : ObservationLimits}
    (named : ∀ record ∈ collection, record.Named observation.ipc) {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (w : WholeWireWith collection observation input table slots) {block : FileBlock}
    (member : block ∈ w.footer.blocks) {metadataSize codec : Nat}
    (envelope : readEnvelope observation.ipc input block.offset = .ok (.metadata metadataSize))
    (names : readBodyCodec observation.ipc (input.slice (block.offset + 8) metadataSize) =
      .ok (some codec))
    (missing : lookupRecord collection codec = none) : False := by
  obtain ⟨rows, slot, wire⟩ := records_mem w.records member
  exact blockWireWith_unsupported named envelope names missing wire

/-! ## The default collection and the allowlist policy -/

private theorem lookup_allowed (allowed : BodyCodec → Bool) (limits : Mixed.Limits) (codec : Nat) :
    lookupRecord (allowedRecordCodecs allowed limits) codec =
      if codec = 0 ∧ allowed .lz4Frame = true then some (lz4Record limits)
      else if codec = 1 ∧ allowed .zstd = true then some (zstdRecord limits.zstdBatch)
      else none := by
  cases h1 : allowed .lz4Frame <;> cases h2 : allowed .zstd <;>
    rcases codec with _ | _ | codec <;>
    simp [allowedRecordCodecs, lookupRecord, lz4Record, zstdRecord, RecordCodec.ofEntry,
      lz4Entry, h1, h2]

private theorem block_to {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {block : FileBlock} {rows : List Row}
    {codec : BodyCodec} (ok : codec ≠ .uncompressed → allowed codec = true)
    (wire : BlockWire limits input schemaSize fields block rows codec) :
    BlockWireWith (allowedRecordCodecs allowed limits) limits.observation input schemaSize
      fields block rows codec.slot := by
  cases wire with
  | uncompressed w => exact .plain w
  | lz4Frame w =>
    have yes := ok (by decide)
    exact .coded (by rw [lookup_allowed]; simp [yes]) (lz4Record_iff.1 w)
  | zstd w =>
    have yes := ok (by decide)
    exact .coded (record := zstdRecord limits.zstdBatch) (by rw [lookup_allowed]; simp [yes]) w

private theorem block_of {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {block : FileBlock} {rows : List Row}
    {slot : Option Nat}
    (wire : BlockWireWith (allowedRecordCodecs allowed limits) limits.observation input
      schemaSize fields block rows slot) :
    ∃ codec, codec.slot = slot ∧ (codec ≠ .uncompressed → allowed codec = true) ∧
      BlockWire limits input schemaSize fields block rows codec := by
  cases wire with
  | plain w => exact ⟨.uncompressed, rfl, fun h => absurd rfl h, .uncompressed w⟩
  | @coded codec record found witness =>
    rw [lookup_allowed] at found
    split at found
    · rename_i c0
      cases found
      obtain ⟨rfl, yes⟩ := c0
      exact ⟨.lz4Frame, rfl, fun _ => yes, .lz4Frame (lz4Record_iff.2 witness)⟩
    · split at found
      · rename_i c1
        cases found
        obtain ⟨rfl, yes⟩ := c1
        exact ⟨.zstd, rfl, fun _ => yes, .zstd witness⟩
      · cases found

private theorem records_to {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {blocks : List FileBlock}
    {observations : List (List Row)} {codecs : List BodyCodec}
    (ok : ∀ codec ∈ codecs, codec ≠ .uncompressed → allowed codec = true)
    (wire : RecordsWire limits input schemaSize fields blocks observations codecs) :
    RecordsWireWith (allowedRecordCodecs allowed limits) limits.observation input schemaSize
      fields blocks observations (codecs.map BodyCodec.slot) := by
  induction wire with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (block_to (ok _ (by simp)) head)
      (ih fun codec member => ok codec (List.mem_cons_of_mem _ member))

private theorem records_of {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {blocks : List FileBlock}
    {observations : List (List Row)} {slots : List (Option Nat)}
    (wire : RecordsWireWith (allowedRecordCodecs allowed limits) limits.observation input
      schemaSize fields blocks observations slots) :
    ∃ codecs, codecs.map BodyCodec.slot = slots ∧
      (∀ codec ∈ codecs, codec ≠ .uncompressed → allowed codec = true) ∧
      RecordsWire limits input schemaSize fields blocks observations codecs := by
  induction wire with
  | nil => exact ⟨[], rfl, by simp, .nil⟩
  | cons head _ ih =>
    obtain ⟨codec, slotEq, ok, block⟩ := block_of head
    obtain ⟨codecs, slotsEq, oks, rest⟩ := ih
    refine ⟨codec :: codecs, by simp [slotEq, slotsEq], ?_, .cons block rest⟩
    intro c member
    rcases List.mem_cons.mp member with rfl | member
    · exact ok
    · exact oks c member

private def whole_to {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {codecs : List BodyCodec}
    (ok : ∀ codec ∈ codecs, codec ≠ .uncompressed → allowed codec = true)
    (w : WholeWire limits input table codecs) :
    WholeWireWith (allowedRecordCodecs allowed limits) limits.observation input table
      (codecs.map BodyCodec.slot) :=
  ⟨w.span, w.footer, w.schema, w.footerRead, w.footerSpan, w.schemaMatches, w.footerBlocks,
    w.eos, records_to ok w.records, w.fieldsExact⟩

private theorem whole_of {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (w : WholeWireWith (allowedRecordCodecs allowed limits) limits.observation input table
      slots) :
    ∃ codecs, codecs.map BodyCodec.slot = slots ∧
      (∀ codec ∈ codecs, codec ≠ .uncompressed → allowed codec = true) ∧
      Nonempty (WholeWire limits input table codecs) := by
  obtain ⟨codecs, slotsEq, ok, records⟩ := records_of w.records
  exact ⟨codecs, slotsEq, ok, ⟨⟨w.span, w.footer, w.schema, w.footerRead, w.footerSpan,
    w.schemaMatches, w.footerBlocks, w.eos, records, w.fieldsExact⟩⟩⟩

private theorem slot_none {codec : BodyCodec} (h : codec.slot = none) :
    codec = .uncompressed := by
  cases codec <;> simp_all [BodyCodec.slot]

private theorem slots_injective {codecs codecs' : List BodyCodec}
    (same : codecs'.map BodyCodec.slot = codecs.map BodyCodec.slot) : codecs' = codecs := by
  induction codecs generalizing codecs' with
  | nil => simpa using same
  | cons codec rest ih =>
    cases codecs' with
    | nil => simp at same
    | cons codec' rest' =>
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨head, tail⟩ := same
      have : codec' = codec := by
        cases codec <;> cases codec' <;> simp_all [BodyCodec.slot]
      rw [this, ih tail]

theorem standard_eq (limits : Mixed.Limits) :
    allowedRecordCodecs (fun _ => true) limits = standardRecordCodecs limits := rfl

/-- The mixed witness with existing codec tags is the collection witness over
the default collection, with the corresponding slots. -/
theorem wholeWire_iff {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} :
    Nonempty (WholeWire limits input table codecs) ↔
      Nonempty (WholeWireWith (standardRecordCodecs limits) limits.observation input table
        (codecs.map BodyCodec.slot)) := by
  rw [← standard_eq]
  constructor
  · rintro ⟨w⟩
    exact ⟨whole_to (fun _ _ _ => rfl) w⟩
  · rintro ⟨w⟩
    obtain ⟨codecs', slotsEq, _, w'⟩ := whole_of w
    have same : codecs' = codecs := slots_injective slotsEq
    exact same ▸ w'

/-- `Mixed.RelWith allowed` is the collection relation over the default
collection restricted to the allowed compressed codecs, with uncompressed
records admitted exactly when `allowed .uncompressed`. -/
theorem relWith_iff {allowed : BodyCodec → Bool} {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} :
    RelWith allowed limits input table ↔
      RelCollection (allowed .uncompressed) (allowedRecordCodecs allowed limits)
        limits.observation input table := by
  constructor
  · rintro ⟨codecs, ⟨w⟩, all⟩
    refine ⟨_, ⟨whole_to (fun codec member _ => all codec member) w⟩, ?_⟩
    intro none_mem
    obtain ⟨codec, member, slotEq⟩ := List.mem_map.mp none_mem
    exact slot_none slotEq ▸ all codec member
  · rintro ⟨slots, ⟨w⟩, plain⟩
    obtain ⟨codecs, rfl, ok, w'⟩ := whole_of w
    refine ⟨codecs, w', fun codec member => ?_⟩
    by_cases u : codec = .uncompressed
    · subst u
      exact plain (List.mem_map.mpr ⟨_, member, rfl⟩)
    · exact ok codec member u

theorem rel_iff {limits : Mixed.Limits} {input : KBytes} {table : AbstractTable} :
    Rel limits input table ↔
      RelCollection true (standardRecordCodecs limits) limits.observation input table := by
  rw [← standard_eq]
  exact relWith_iff

end Silmaril.Proofs.Formats.Feather.V2.MixedCollection
