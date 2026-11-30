module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer

open Silmaril.Formats
open Parquet Parquet.RecursiveSchema Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Writer
open RecursiveSchema.ListPath.Rows (Atom)
open RecursiveSchema.Repeated.Chunk.Writer (encodeSection)
open Arrow.RecursiveSchema.Stream.Events (declarations fieldName)

private theorem byteArrays_exact (words : List Rows.Payload)
    (typed : ∀ word ∈ words, ∃ bytes, word = .byteArray bytes) :
    (byteArrays words).map Rows.Payload.byteArray = words := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    obtain ⟨bytes, rfl⟩ := typed word (by simp)
    change .byteArray bytes :: (byteArrays rest).map Rows.Payload.byteArray = .byteArray bytes :: rest
    rw [ih fun value member => typed value (List.mem_cons_of_mem _ member)]

public theorem byteArray_column {limits : Tree.Physical.Writer.Limits} {checksum : Bool} {leaf : Tree.LeafPlan Tree.Physical.Kind}
    {offset : Nat} {atoms : List (Atom Rows.Payload)}
    {column : Tree.Writer.WrittenColumn Tree.Physical.Kind}
    (wire : Tree.Writer.ColumnWireFor (encoding limits) limits.tree checksum leaf offset atoms column)
    (typed : leaf.path.kind = .byteArray) :
    let words := atoms.filterMap (·.word)
    let bytes := byteArrays words
    ∃ scalars, Plain.ByteArray.encode limits.values bytes = .ok scalars ∧
      bytes.map Rows.Payload.byteArray = words ∧ column.index.metadata.metadata.physicalType = .byteArray ∧
      column.page.body =
        ((encodeSection (repetitions leaf) (atoms.map (·.repetition))).append
          (encodeSection (definitions leaf) (atoms.map (·.definition)))).append scalars := by
  have fits : ∀ word ∈ atoms.filterMap (·.word), ∃ bytes, word = .byteArray bytes := by
    intro word member
    obtain ⟨atom, inAtoms, exact⟩ := List.mem_filterMap.mp member
    have accepted := List.all_eq_true.mp wire.valuesFit atom inAtoms
    cases word with
    | byteArray bytes => exact ⟨bytes, rfl⟩
    | mixed value => simp [encoding, values, typed, exact] at accepted
  have measured : ∃ n, Plain.ByteArray.measure limits.values (byteArrays (atoms.filterMap (·.word))) = .ok n := by
    simpa [encoding, values, typed, Function.comp_def] using wire.valueMeasure
  obtain ⟨_, measured⟩ := measured
  refine ⟨Bytes.ofList (Plain.ByteArray.wire (byteArrays (atoms.filterMap (·.word)))),
    ?_, byteArrays_exact _ fits, ?_, ?_⟩
  · simp [Plain.ByteArray.encode, measured, Except.map]
  · rw [wire.index]
    exact congrArg Repeated.LeafKind.physical typed
  · simpa [RecursiveSchema.ListPath.Writer.bodyFor,
      encoding, values, typed, Function.comp_def] using wire.frame.body

public theorem readback_events {limits : Tree.Physical.Writer.Limits} {input : Input} {output : Output} {groups : List WrittenGroup}
    (readback : Readback limits input output groups) :
    ∃ events, Rows.Events.read limits.tree.schema.snapshot limits.reader output.bytes = .ok events ∧
      declarations events.1 = input.schema.fields.map (fun field => (fieldName field, field)) ∧
      events.2.batches.map (observation ∘ Rows.Events.eraseBatch) = input.groups ∧ events.2.termination = .eos := by
  obtain ⟨source, opened, _, schema, _, _, count, groups⟩ := readback.original
  have accepted : ∃ events, Rows.Events.read limits.tree.schema.snapshot limits.reader output.bytes = .ok events := by
    rw [Rows.Events.read, opened]
    unfold Rows.Events.readSource Reader.Recursive.GroupsFor.events
    exact ⟨_, Reader.readAll_opened _⟩
  obtain ⟨events, accepted⟩ := accepted
  have native : Rows.Events.readSource limits.reader source.schema = .ok events := by
    simpa only [Rows.Events.read, opened] using accepted
  have wire := Rows.Events.readSource_wire native
  have reads := Tree.Writer.GroupsReadbackFor.observations groups
  have all : (List.range source.snapshot.groupCount).mapM (Rows.readGroup source.schema limits.reader) =
      .ok (input.groups.map fun batch => (⟨batch.rowCount, batch.rows⟩ : Rows.Observation)) := by
    rw [count, List.range_eq_range', List.mapM_eq_ok_iff_forall₂, List.forall₂_map_right_iff]
    refine (List.mapM_eq_ok_iff_forall₂.mp reads).imp ?_
    intro ordinal batch exact
    cases read : Rows.readGroupChecked source.schema limits.reader ordinal with
    | error cause => simp [read, Except.map] at exact
    | ok checked =>
      simp [read, Except.map] at exact
      subst batch
      simp [Rows.readGroup, read, Except.map, observation]
  obtain ⟨observed, eos⟩ := wire.logical.completed.success all
  have fields := congrArg Arrow.RecursiveSchema.Schema.fields schema
  change Rows.Events.fields source.schema = input.schema.fields at fields
  refine ⟨events, accepted, fields ▸ wire.logical.fieldsExact, ?_, eos⟩
  rw [← List.map_map, observed, List.map_map]
  simp [Function.comp_def, observation]

public theorem emit_wire {limits : Tree.Physical.Writer.Limits} {input : Input} {out : Output}
    (written : emit limits input = .ok out) :
    ∃ groups, Construction limits input out groups ∧ Readback limits input out groups := by
  unfold emit at written
  cases emitted : emitChecked limits input with
  | error cause => simp [emitted, Except.map] at written
  | ok checked =>
    simp [emitted, Except.map] at written
    subst out
    exact ⟨checked.built.groups, checked.built.construction, checked.readback⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer
