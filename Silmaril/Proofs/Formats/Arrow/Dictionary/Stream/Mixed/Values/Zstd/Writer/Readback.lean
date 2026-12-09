module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms
import Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Internal
open Values.Writer (observeBase reference)
open Signed.Writer (RecordColumn)
open Values.Compressed.Writer (schemaSize)

private theorem selectBuffer_bytes (policy : Policy) {bytes : KBytes} (wf : bytes.wf = true) :
    (selectBuffer policy bytes).logicalBytes = bytes.toList := by
  have extent := KBytes.length_toList bytes wf
  by_cases empty : bytes.len = 0
  · simpa [selectBuffer, empty, BodyCompression.Zstd.Writer.Input.logicalBytes] using
      (List.length_eq_zero_iff.mp (extent.trans empty)).symm
  · cases policy with
    | literal => simp [selectBuffer, empty, BodyCompression.Zstd.Writer.Input.logicalBytes]
    | uniformRuns =>
      simp only [selectBuffer, ite_eq_right empty]
      split
      · rfl
      · cases content : bytes.toList with
        | nil => exact content
        | cons first rest =>
          by_cases uniform : (rest.all (· == first)) = true
          · simp only [ite_eq_left uniform, BodyCompression.Zstd.Writer.Input.logicalBytes]
            apply Eq.symm
            apply List.eq_replicate_iff.mpr
            rw [content] at extent
            refine ⟨extent, ?_⟩
            intro byte member
            rcases List.mem_cons.mp member with rfl | inTail
            · rfl
            · exact beq_iff_eq.mp (List.all_eq_true.mp uniform byte inTail)
          · simpa [uniform, BodyCompression.Zstd.Writer.Input.logicalBytes] using content

theorem buffer_at {limits : BodyCompression.Zstd.Writer.Limits} {policy : Policy}
    {buffers : List KBytes} {body : BodyCompression.Zstd.Writer.Body}
    (written : BodyCompression.Zstd.Writer.emit limits (buffers.map (selectBuffer policy)) = .ok body)
    {ordinal : Nat} {logical : KBytes} (selected : buffers[ordinal]? = some logical) (wf : logical.wf = true) :
    ∃ descriptor decoded expanded,
      body.descriptors[ordinal]? = some descriptor ∧
      BodyCompression.readBuffers limits.body body.bytes.len body.bytes body.descriptors = .ok decoded ∧
      decoded[ordinal]? = some expanded ∧ expanded.plan.wire = descriptor ∧
      (body.bytes.slice descriptor.offset descriptor.length).toList =
        (BodyCompression.Zstd.Writer.Internal.piece (selectBuffer policy logical)).toList ∧
      expanded.bytes.toList = logical.toList ∧ BodyCompression.BufferWire limits.body body.bytes expanded := by
  have selectedForm : (buffers.map (selectBuffer policy))[ordinal]? = some (selectBuffer policy logical) := by
    simp [List.getElem?_map, selected]
  obtain ⟨descriptor, decoded, expanded, atDescriptor, parsed, atExpanded, wire, _, physical, _, bytes, relation⟩ :=
    (BodyCompression.Zstd.Writer.emit_sound written).buffer_at selectedForm
  exact ⟨descriptor, decoded, expanded, atDescriptor, parsed, atExpanded, wire, physical,
    bytes.trans (selectBuffer_bytes policy wf), relation⟩

theorem emit_roundtrip {limits : Values.Zstd.Limits} {policy : Policy}
    {input : Values.Writer.Input} {wire : KBytes} (written : emit limits policy input = .ok wire) :
    ∃ bases batches, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map Values.Writer.ObservedColumn.indices?) = input.records.map (List.map RecordColumn.indices?) ∧
      Stream.Internal.openWith (Values.Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes)
        limits.typed.stream wire =
        .ok (schemaSize input.fields, (true, input.fields)) ∧
      Values.Zstd.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ ∧
      Values.Zstd.TraceWire limits wire ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ := by
  cases checked : emitChecked limits policy input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨bases, batches, order, expanded, schema, parsed⟩ := result.property
    obtain ⟨perm, ids⟩ := Stream.Many.Writer.Internal.checked_order order
    obtain ⟨typed, slots⟩ := Values.Writer.Internal.records_reference expanded
    have observedIds : (bases.map observeBase).map Prod.fst = input.baseOrder := by
      rw [List.map_map]
      exact ids
    exact ⟨bases.map observeBase, batches, perm.map observeBase, observedIds, typed, slots, schema, parsed,
      Values.Zstd.read_wire parsed⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer
