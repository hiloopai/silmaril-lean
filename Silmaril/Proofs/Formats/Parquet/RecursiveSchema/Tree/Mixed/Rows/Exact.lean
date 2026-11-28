module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.RecursiveSchema
open Tree.Mixed Tree.Mixed.Rows
open Tree.Occurrences (Tape addressedPage)
open Silmaril.Formats.Parquet.RecursiveSchema.Chunk (Address)

private theorem boolean_tape_atoms (address : Address) (span : Footer.Span)
    (observed : Boolean.Chunk.Observation) :
    (booleanTape address span observed).atoms =
      observed.pages.flatMap (booleanAtoms ∘ Boolean.Chunk.ObservedPage.decoded) := by
  simp only [Tape.atoms, booleanTape, List.toList_toArray, booleanAddressed, addressedPage, List.map_flatMap,
    List.map_map, Function.comp_def, List.zipIdx_map_fst]
  have collect : ∀ (pages : List Boolean.Chunk.ObservedPage) (first : Nat),
      (pages.zipIdx first).flatMap (fun pair => booleanAtoms pair.1.decoded) =
        pages.flatMap (fun page => booleanAtoms page.decoded) := by
    intro pages
    induction pages with
    | nil => simp
    | cons page pages ih =>
      intro first
      simp [ih]
  exact collect observed.pages 0

public theorem tape_atoms {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : Tree.LeafPlan Tree.Mixed.Kind}
    (carrier : Carrier snapshot width group column leaf) (observed : carrier.Observation) :
    (tape carrier observed).atoms = originalAtoms carrier observed := by
  cases carrier with
  | signed kind original exact =>
    simpa [tape, signedTape, Tape.atoms, originalAtoms, List.map_map, Function.comp_def] using
      congrArg (List.map signedAtom) (Tree.Rows.tape_atoms original.carrier observed)
  | boolean kind original =>
    exact boolean_tape_atoms _ _ _

private theorem values_length {plan : Boolean.Plan} {suffix : Bytes} {start : ListPath.Chunk.State}
    {ceiling : Nat} {sections : ListPath.Chunk.Sections} {reps defs : List Nat} {decoded : Boolean.Chunk.Decoded}
    (wire : Boolean.Chunk.SlotsWire plan suffix start ceiling sections reps defs decoded) :
    decoded.values.length = defs.length := by
  simpa [Boolean.Chunk.mask] using congrArg List.length wire.present

public theorem boolean_axes {limits : Boolean.Chunk.Limits} {plan : Boolean.Plan} {source : Bytes}
    {frame : Page.Frame} {start : ListPath.Chunk.State} {remaining ceiling : Nat} {decoded : Boolean.Chunk.Decoded}
    (wire : Boolean.Chunk.DataWire limits plan source frame start remaining ceiling decoded) :
    (booleanAtoms decoded).map (fun atom => (atom.repetition, atom.definition)) =
      decoded.repetitions.zip decoded.definitions ∧
    (booleanAtoms decoded).map (·.word) = decoded.values.map (·.map Payload.boolean) := by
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
  unfold booleanAtoms
  apply ListPath.Chunk.atoms_axes
  simp [List.length_zip, counts.1, counts.2]

private theorem chain_page {snapshot : Snapshot.Checked} {plan : Boolean.Plan} {group column : Nat}
    {limits : Boolean.Chunk.Limits} {carrier : Boolean.Chunk.CarrierFor snapshot plan group column}
    {start stop : ListPath.Chunk.State} {frames : List Page.Frame} {pages : List Boolean.Chunk.ObservedPage}
    (wire : Boolean.Chunk.Chain limits carrier start stop frames pages)
    {page : Boolean.Chunk.ObservedPage} (member : page ∈ pages) :
    Boolean.Chunk.DataWire limits plan snapshot.bytes page.frame page.start
      (carrier.chunk.metadata.numValues.toNat - page.start.slots) carrier.rowGroup.numRows.toNat page.decoded := by
  induction wire with
  | nil => simp at member
  | cons original _ rest =>
    rcases List.mem_cons.mp member with rfl | later
    · exact original
    · exact rest later

public theorem boolean_page {snapshot : Snapshot.Checked} {plan : Boolean.Plan} {group column : Nat}
    {limits : Boolean.Chunk.Limits} {carrier : Boolean.Chunk.CarrierFor snapshot plan group column}
    {observed : Boolean.Chunk.Observation} (wire : Boolean.Chunk.Wire limits carrier observed)
    {page : Boolean.Chunk.ObservedPage} (member : page ∈ observed.pages) :
    Boolean.Chunk.DataWire limits plan snapshot.bytes page.frame page.start
      (carrier.chunk.metadata.numValues.toNat - page.start.slots) carrier.rowGroup.numRows.toNat page.decoded :=
  chain_page wire.checked member

public theorem project_exact {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Tree.Mixed.Compiled limits snapshot} {caps : Tree.Rows.Limits} (result : Checked compiled caps group) :
    Tree.Rows.Projection.traceFor cells (schemaWidths compiled) result.input.leaves.length limits.maxSchemaDepth
      compiled.schema.fields result.observation.rows =
        some ((result.input.leaves.map fun leaf => originalAtoms leaf.bound.carrier leaf.observation).toArray) := by
  simpa [tapes, Function.comp_def, tape_atoms] using result.exact.exact

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows
