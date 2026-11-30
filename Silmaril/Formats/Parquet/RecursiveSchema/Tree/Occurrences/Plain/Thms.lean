module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Defs
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Wire

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain

open RecursiveSchema.Chunk (Address)
open Repeated

public section

variable {α Payload : Type}

theorem tape_atoms (convert : α → Payload) (address : Address) (span : Footer.Span)
    (observed : PlainLeaf.Chunk.Observation α) :
    (tape convert address span observed).atoms = observed.pages.flatMap (fun page => atoms convert page.decoded) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.tape_atoms convert address span observed

theorem axes {decode : PlainLeaf.Chunk.ValueDecoder α} {limits : PlainLeaf.Chunk.Limits} {plan : PlainLeaf.Plan}
    {source : Bytes} {frame : Page.Frame} {start : ListPath.Chunk.State} {remaining ceiling : Nat}
    {decoded : PlainLeaf.Chunk.Decoded α} (convert : α → Payload)
    (wire : PlainLeaf.Chunk.DataWire decode limits plan source frame start remaining ceiling decoded) :
    (atoms convert decoded).map (fun atom => (atom.repetition, atom.definition)) =
      decoded.repetitions.zip decoded.definitions ∧
    (atoms convert decoded).map (·.word) = decoded.values.map (·.map convert) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.axes convert wire

theorem original_slot {convert : α → Payload} {address : Address} {span : Footer.Span}
    {observed : PlainLeaf.Chunk.Observation α} {index : Nat} {point : Repeated.Rows.Point}
    (found : ((tape convert address span observed).slots[index]?.map (·.point)) = some point) :
    OriginalBoundary convert address span observed (.slot point) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.original_slot found

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain
