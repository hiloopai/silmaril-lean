module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.RecursiveSchema
open Tree.Mixed Tree.Mixed.Rows
open Tree.Occurrences (Tape addressedPage)
open Silmaril.Formats.Parquet.RecursiveSchema.Chunk (Address)

public theorem tape_atoms {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : Tree.LeafPlan Tree.Mixed.Kind}
    (carrier : Carrier snapshot width group column leaf) (observed : carrier.Observation) :
    (tape carrier observed).atoms = originalAtoms carrier observed := by
  cases carrier with
  | signed kind original exact =>
    simpa [tape, signedTape, Tape.atoms, originalAtoms, List.map_map, Function.comp_def] using
      congrArg (List.map signedAtom) (Tree.Rows.tape_atoms original.carrier observed)
  | boolean kind original =>
    exact Tree.Occurrences.Plain.tape_atoms Payload.boolean _ original.span observed

public theorem boolean_axes {limits : Boolean.Chunk.Limits} {plan : Boolean.Plan} {source : Bytes}
    {frame : Page.Frame} {start : ListPath.Chunk.State} {remaining ceiling : Nat} {decoded : Boolean.Chunk.Decoded}
    (wire : Boolean.Chunk.DataWire limits plan source frame start remaining ceiling decoded) :
    (booleanAtoms decoded).map (fun atom => (atom.repetition, atom.definition)) =
      decoded.repetitions.zip decoded.definitions ∧
    (booleanAtoms decoded).map (·.word) = decoded.values.map (·.map Payload.boolean) :=
  Tree.Occurrences.Plain.axes Payload.boolean wire

public theorem boolean_page {snapshot : Snapshot.Checked} {plan : Boolean.Plan} {group column : Nat}
    {limits : Boolean.Chunk.Limits} {carrier : Boolean.Chunk.CarrierFor snapshot plan group column}
    {observed : Boolean.Chunk.Observation} (wire : Boolean.Chunk.Wire limits carrier observed)
    {page : Boolean.Chunk.ObservedPage} (member : page ∈ observed.pages) :
    Boolean.Chunk.DataWire limits plan snapshot.bytes page.frame page.start
      (carrier.chunk.metadata.numValues.toNat - page.start.slots) carrier.rowGroup.numRows.toNat page.decoded :=
  Repeated.PlainLeaf.Chunk.Wire.page_wire wire member

public theorem project_exact {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Tree.Mixed.Compiled limits snapshot} {caps : Tree.Rows.Limits} (result : Checked compiled caps group) :
    Tree.Rows.Projection.traceFor cells (schemaWidths compiled) result.input.leaves.length limits.maxSchemaDepth
      compiled.schema.fields result.observation.rows =
        some ((result.input.leaves.map fun leaf => originalAtoms leaf.bound.carrier leaf.observation).toArray) := by
  simpa [tapes, Function.comp_def, tape_atoms] using result.exact.exact

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows
