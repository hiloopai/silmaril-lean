module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Complete.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Proofs.Formats.Feather.V2.Lz4Complete
import Silmaril.Proofs.Formats.Feather.V2.MixedCollectionChecked
import Silmaril.Formats.Feather.V2.Mixed.Collection.Thms
import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Thms
import Silmaril.Formats.Feather.V2.Zstd.Complete.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! Completeness of the collection reader `readFileWith` for `WholeWireWith`,
from codec-local completeness and naming of each entry. -/

namespace Silmaril.Proofs.Formats.Feather.V2.MixedCollectionComplete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Proofs.Formats.Feather.V2.Complete (blocksFit_bound readBlock_of_record)

theorem readIndex_of_wire {collection : List RecordCodec} {observation : ObservationLimits}
    {input : KBytes} {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith collection observation input table slots) :
    ∃ index : Index input, readIndex observation.ipc input = .ok index ∧
      index.footer = wire.footer ∧ index.schemaEnd = 16 + wire.schema.size := by
  obtain ⟨message, hMessage, hHeader, hBodyLength⟩ := wire.schema.message
  have bound := blocksFit_bound wire.footerBlocks
  refine ⟨⟨wire.span, wire.footer, 16 + wire.schema.size, wire.footerBlocks⟩, ?_, rfl, rfl⟩
  simp only [readIndex, bind, Except.bind, wire.footerSpan, wire.footerRead, wire.schema.envelope,
    hMessage, hHeader, hBodyLength, wire.schemaMatches, wire.eos]
  rw [ite_eq_right (by omega)]
  simp [wire.footerBlocks, pure, Except.pure]

/-- One block of the relation is read with its rows and slot, given complete
and named entries and the admission of the selected entry. -/
theorem readRecordWith_complete {collection : List CheckedRecordCodec}
    {admit : CheckedRecordCodec → RecordAdmission}
    (complete : ∀ checked ∈ collection, checked.CompleteOn (admit checked))
    {observation : ObservationLimits}
    (named : ∀ checked ∈ collection, checked.record.Named observation.ipc)
    {input : KBytes} {index : Index input} {ordinal : Nat} {block : FileBlock}
    (member : block ∈ index.footer.blocks) {rows : List Row} {slot : Option Nat}
    (wire : BlockWireWith (collection.map (·.record)) observation input (index.schemaEnd - 16)
      index.footer.fields block rows slot)
    (admitted : ∀ codec checked, lookupChecked collection codec = some checked →
      checked.record.Wire input (index.schemaEnd - 16) index.footer.fields block rows →
      admit checked input (index.schemaEnd - 16) index.footer.fields block rows) :
    readRecordWith collection observation index ordinal block member = .ok (rows, slot) := by
  have namedRecords : ∀ record ∈ collection.map (·.record), record.Named observation.ipc := by
    intro record member
    obtain ⟨checked, member', rfl⟩ := List.mem_map.mp member
    exact named checked member'
  obtain ⟨size, envelope, codecSlot⟩ := blockWireWith_slot namedRecords wire
  have slotRead : readSlot observation.ipc input block = .ok slot :=
    readSlot_ok.2 ⟨size, envelope, codecSlot⟩
  cases wire with
  | plain plainWire =>
    obtain ⟨record⟩ := plainWire
    obtain ⟨frame, hBlock, hDecode, _⟩ := readBlock_of_record index member record
    have plainRead : readPlain observation index block member = .ok rows := by
      simp [readPlain, hBlock, hDecode, bind, Except.bind]
    simp [readRecordWith, slotRead, plainRead, Except.mapError, bind, Except.bind, pure,
      Except.pure]
  | @coded codec record found witness =>
    rw [MixedCollectionChecked.lookup_map] at found
    cases hl : lookupChecked collection codec with
    | none => rw [hl] at found; cases found
    | some checked =>
      rw [hl] at found
      cases found
      have entry : checked ∈ collection := List.mem_of_find?_eq_some hl
      have extent : block.offset + block.metadataLength + block.bodyLength ≤ input.len := by
        obtain ⟨_, _, _, _, _, ending⟩ := index.block_range member
        have := index.span.extent
        simp only [FileBlock.endOffset] at ending
        omega
      have read := complete checked entry input (index.schemaEnd - 16) index.footer.fields block
        rows index.span.source extent witness (admitted codec checked hl witness)
      simp [readRecordWith, slotRead, hl, read, Except.mapError, bind, Except.bind, pure,
        Except.pure]

theorem readRecordsWith_complete {collection : List CheckedRecordCodec}
    {admit : CheckedRecordCodec → RecordAdmission}
    (complete : ∀ checked ∈ collection, checked.CompleteOn (admit checked))
    {observation : ObservationLimits}
    (named : ∀ checked ∈ collection, checked.record.Named observation.ipc)
    {input : KBytes} {index : Index input}
    (admitted : ∀ block ∈ index.footer.blocks, ∀ rows codec checked,
      lookupChecked collection codec = some checked →
      checked.record.Wire input (index.schemaEnd - 16) index.footer.fields block rows →
      admit checked input (index.schemaEnd - 16) index.footer.fields block rows) :
    ∀ (ordinal : Nat) (blocks : List {block // block ∈ index.footer.blocks})
      {batches : List (List Row)} {slots : List (Option Nat)},
      RecordsWireWith (collection.map (·.record)) observation input (index.schemaEnd - 16)
        index.footer.fields (blocks.map (·.val)) batches slots →
      readRecordsWith collection observation index ordinal blocks = .ok (batches, slots)
  | _, [], _, _, .nil => rfl
  | ordinal, block :: blocks, _, _, .cons head rest => by
    have one := readRecordWith_complete complete named (ordinal := ordinal) block.property head
      (fun codec checked found witness =>
        admitted block.val block.property _ codec checked found witness)
    have tail := readRecordsWith_complete complete named admitted (ordinal + 1) blocks rest
    simp [readRecordsWith, one, tail, bind, Except.bind, pure, Except.pure]

/-- Completeness of `readFileWith` over a caller-supplied collection. -/
theorem readFileWith_complete {collection : List CheckedRecordCodec}
    {admit : CheckedRecordCodec → RecordAdmission}
    (complete : ∀ checked ∈ collection, checked.CompleteOn (admit checked))
    {observation : ObservationLimits}
    (named : ∀ checked ∈ collection, checked.record.Named observation.ipc)
    {input : KBytes} {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (collection.map (·.record)) observation input table slots)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows codec checked,
      lookupChecked collection codec = some checked →
      checked.record.Wire input wire.schema.size wire.footer.fields block rows →
      admit checked input wire.schema.size wire.footer.fields block rows) :
    readFileWith collection observation input = .ok (table, slots) := by
  obtain ⟨index, hIndex, hFooter, hEnd⟩ := readIndex_of_wire wire
  have schemaSize : index.schemaEnd - 16 = wire.schema.size := by omega
  have records := wire.records
  rw [← schemaSize, ← hFooter] at records
  rw [← List.attach_map_subtype_val index.footer.blocks] at records
  have read := readRecordsWith_complete complete named (index := index)
    (by rw [schemaSize, hFooter]; exact admitted) 0 index.footer.blocks.attach records
  simp only [readFileWith, hIndex, Except.mapError, bind, Except.bind, read, pure, Except.pure,
    hFooter]
  rw [← wire.fieldsExact]

/-! ## The built-in entries -/

theorem lz4Checked_complete (limits : Mixed.Limits) :
    (lz4Checked limits).CompleteOn lz4Admitted := by
  intro input schemaSize fields block rows source extent wire compact
  obtain ⟨record⟩ := lz4Record_iff.2 wire
  have read := Lz4Complete.readRecord_complete source extent compact record
  simp [lz4Checked, read, Except.mapError]

theorem zstdChecked_complete (limits : Mixed.Limits) :
    (zstdChecked limits).CompleteOn (zstdAdmitted limits) := by
  intro input schemaSize fields block rows _ _ wire admitted
  obtain ⟨record⟩ := wire
  obtain ⟨schema, recordAdmitted⟩ := admitted record
  have read := Zstd.readRecord_complete schema record recordAdmitted
  simp [zstdChecked, read, Except.mapError]

theorem standardChecked_complete (limits : Mixed.Limits) :
    ∀ checked ∈ standardChecked limits,
      checked.CompleteOn (standardAdmitted limits checked) := by
  intro checked member
  simp only [standardChecked, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have zero : (lz4Checked limits).record.codec = 0 := rfl
    simpa [standardAdmitted, zero] using lz4Checked_complete limits
  · have one : (zstdChecked limits).record.codec = 1 := rfl
    simpa [standardAdmitted, one] using zstdChecked_complete limits

theorem standardChecked_named (limits : Mixed.Limits) :
    ∀ checked ∈ standardChecked limits, checked.record.Named limits.observation.ipc := by
  intro checked member
  have := standard_named limits checked.record
    (by rw [← standardChecked_records]; exact List.mem_map_of_mem member)
  exact this

/-- The default collection is complete: every collection witness over the
default record codecs is read by the dispatching reader with exactly its
table and slots, when its LZ4_FRAME records pass the body rope guard and its
ZSTD records pass the ZSTD schema and record guards. -/
theorem readFileWith_standard_complete {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (standardRecordCodecs limits) limits.observation input table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      zstdAdmitted limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) := by
  refine readFileWith_complete (standardChecked_complete limits) (standardChecked_named limits)
    (wire : WholeWireWith ((standardChecked limits).map (·.record)) limits.observation input
      table slots) ?_
  intro block member rows codec checked found witness
  have entry : checked ∈ standardChecked limits := List.mem_of_find?_eq_some found
  simp only [standardChecked, List.mem_cons, List.not_mem_nil, or_false] at entry
  rcases entry with rfl | rfl
  · have zero : (lz4Checked limits).record.codec = 0 := rfl
    simp only [standardAdmitted, zero, ite_true]
    exact lz4 block member rows witness
  · have one : (zstdChecked limits).record.codec = 1 := rfl
    simp only [standardAdmitted, one]
    exact zstd block member rows

/-! ## The declarative schema-name bound -/

theorem zstdAdmitted_iff (limits : Mixed.Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (block : FileBlock) (rows : List Row) :
    zstdAdmitted limits input schemaSize fields block rows ↔
      zstdFitted limits input schemaSize fields block rows := by
  constructor
  · intro admitted record
    obtain ⟨schema, recordAdmitted⟩ := admitted record
    exact ⟨(Zstd.schemaAdmitted_iff record).1 schema, recordAdmitted⟩
  · intro fitted record
    obtain ⟨schema, recordAdmitted⟩ := fitted record
    exact ⟨(Zstd.schemaAdmitted_iff record).2 schema, recordAdmitted⟩

theorem zstdChecked_complete_of_fits (limits : Mixed.Limits) :
    (zstdChecked limits).CompleteOn (zstdFitted limits) :=
  fun input schemaSize fields block rows source extent wire fitted =>
    zstdChecked_complete limits input schemaSize fields block rows source extent wire
      ((zstdAdmitted_iff limits input schemaSize fields block rows).2 fitted)

/-- `readFileWith_standard_complete` with the declarative schema-name bound
for the ZSTD records. -/
theorem readFileWith_standard_complete_of_fits {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (standardRecordCodecs limits) limits.observation input table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      zstdFitted limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) :=
  readFileWith_standard_complete wire lz4 fun block member rows =>
    (zstdAdmitted_iff limits input _ _ block rows).2 (zstd block member rows)

/-! ## The declarative frame-work fit -/

theorem zstdAdmitted_iff_charged (limits : Mixed.Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (block : FileBlock) (rows : List Row) :
    zstdAdmitted limits input schemaSize fields block rows ↔
      zstdCharged limits input schemaSize fields block rows := by
  constructor
  · intro admitted record
    obtain ⟨schema, recordAdmitted⟩ := admitted record
    exact ⟨(Zstd.schemaAdmitted_iff record).1 schema,
      (Zstd.recordAdmitted_iff record).1 recordAdmitted⟩
  · intro charged record
    obtain ⟨schema, fits⟩ := charged record
    exact ⟨(Zstd.schemaAdmitted_iff record).2 schema, (Zstd.recordAdmitted_iff record).2 fits⟩

theorem zstdChecked_complete_of_charge (limits : Mixed.Limits) :
    (zstdChecked limits).CompleteOn (zstdCharged limits) :=
  fun input schemaSize fields block rows source extent wire charged =>
    zstdChecked_complete limits input schemaSize fields block rows source extent wire
      ((zstdAdmitted_iff_charged limits input schemaSize fields block rows).2 charged)

/-- `readFileWith_standard_complete` with every ZSTD premise declarative. -/
theorem readFileWith_standard_complete_of_charge {limits : Mixed.Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (standardRecordCodecs limits) limits.observation input table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      zstdCharged limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) :=
  readFileWith_standard_complete wire lz4 fun block member rows =>
    (zstdAdmitted_iff_charged limits input _ _ block rows).2 (zstd block member rows)

end Silmaril.Proofs.Formats.Feather.V2.MixedCollectionComplete
