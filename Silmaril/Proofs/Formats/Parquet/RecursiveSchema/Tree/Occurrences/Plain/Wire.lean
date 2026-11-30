module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain

open Silmaril.Formats Parquet RecursiveSchema
open Tree.Occurrences Tree.Occurrences.Plain
open RecursiveSchema.Chunk (Address)
open RecursiveSchema.Repeated

variable {α Payload : Type}

public theorem tape_atoms (convert : α → Payload) (address : Address) (span : Footer.Span)
    (observed : PlainLeaf.Chunk.Observation α) :
    (tape convert address span observed).atoms = observed.pages.flatMap (fun page => atoms convert page.decoded) := by
  simp only [Tape.atoms, tape, List.toList_toArray, Tree.Occurrences.Plain.addressed, addressedPage, List.map_flatMap,
    List.map_map, Function.comp_def, List.zipIdx_map_fst]
  have collect : ∀ (pages : List (PlainLeaf.Chunk.ObservedPage α)) (first : Nat),
      (pages.zipIdx first).flatMap (fun pair => atoms convert pair.1.decoded) =
        pages.flatMap (fun page => atoms convert page.decoded) := by
    intro pages
    induction pages with
    | nil => simp
    | cons page pages ih =>
      intro first
      simp [ih]
  exact collect observed.pages 0

private theorem values_length {decode : PlainLeaf.Chunk.ValueDecoder α} {plan : PlainLeaf.Plan} {suffix : Bytes}
    {start : ListPath.Chunk.State} {ceiling : Nat} {sections : ListPath.Chunk.Sections} {reps defs : List Nat}
    {decoded : PlainLeaf.Chunk.Decoded α} (wire : PlainLeaf.Chunk.SlotsWire decode plan suffix start ceiling sections reps defs decoded) :
    decoded.values.length = defs.length := by
  simpa [PlainLeaf.Chunk.mask] using congrArg List.length wire.present

public theorem axes {decode : PlainLeaf.Chunk.ValueDecoder α} {limits : PlainLeaf.Chunk.Limits} {plan : PlainLeaf.Plan}
    {source : Bytes} {frame : Page.Frame} {start : ListPath.Chunk.State} {remaining ceiling : Nat}
    {decoded : PlainLeaf.Chunk.Decoded α} (convert : α → Payload)
    (wire : PlainLeaf.Chunk.DataWire decode limits plan source frame start remaining ceiling decoded) :
    (atoms convert decoded).map (fun atom => (atom.repetition, atom.definition)) =
      decoded.repetitions.zip decoded.definitions ∧
    (atoms convert decoded).map (·.word) = decoded.values.map (·.map convert) := by
  have counts : decoded.repetitions.length = decoded.definitions.length ∧
      decoded.values.length = decoded.definitions.length := by
    cases wire with
    | v1 wire =>
      obtain ⟨info, body, reps, defs, kind, enc, defEnc, repEnc, bound, decodedBody, spans, hr, hd, slots⟩ :=
        wire.original
      rw [slots.repetitions, slots.definitions]
      exact ⟨hr.trans hd.symm, values_length slots⟩
    | v2 wire =>
      obtain ⟨info, parts, checked, kind, enc, bound, extent, spans, size, head, rows, nulls, slots, rfl⟩ :=
        wire.original
      change checked.repetitions.length = checked.definitions.length ∧ checked.values.length = checked.definitions.length
      rw [slots.repetitions, slots.definitions]
      exact ⟨spans.count.trans spans.definitionCount.symm, values_length slots⟩
  unfold atoms
  apply ListPath.Chunk.atoms_axes
  simp [List.length_zip, counts.1, counts.2]

public theorem original_slot {convert : α → Payload} {address : Address} {span : Footer.Span}
    {observed : PlainLeaf.Chunk.Observation α} {index : Nat} {point : Repeated.Rows.Point}
    (found : ((tape convert address span observed).slots[index]?.map (·.point)) = some point) :
    OriginalBoundary convert address span observed (.slot point) := by
  obtain ⟨entry, indexed, coordinate⟩ := Option.map_eq_some_iff.mp found
  have member := Array.mem_of_getElem? indexed
  simp only [tape, List.mem_toArray, Tree.Occurrences.Plain.addressed, addressedPage, List.mem_flatMap, List.mem_map] at member
  obtain ⟨⟨page, ordinal⟩, atPage, ⟨atom, slot⟩, atSlot, rfl⟩ := member
  rw [List.mk_mem_zipIdx_iff_le_and_getElem?_sub] at atPage atSlot
  obtain ⟨_, atPage⟩ := atPage
  obtain ⟨lower, atSlot⟩ := atSlot
  change page.start.slots ≤ slot at lower
  refine ⟨page, ordinal, slot - page.start.slots, atom, by simpa using atPage, atSlot, ?_⟩
  have exactSlot : page.start.slots + (slot - page.start.slots) = slot := by omega
  rw [exactSlot]
  exact coordinate.symm

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain
