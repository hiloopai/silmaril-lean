module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs

/-! Addressed tapes from the common uncompressed PLAIN leaf reader. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain

open RecursiveSchema.Chunk (Address)
open RecursiveSchema.ListPath.Rows (Atom)
open Repeated

@[expose] public section

variable {α Payload : Type}

def atoms (convert : α → Payload) (decoded : PlainLeaf.Chunk.Decoded α) : List (Atom Payload) :=
  ListPath.Chunk.atoms (decoded.repetitions.zip decoded.definitions) (decoded.values.map (·.map convert))

def addressed (convert : α → Payload) (address : Address) (observed : PlainLeaf.Chunk.Observation α) :
    List (Addressed Payload) :=
  observed.pages.zipIdx.flatMap fun (page, ordinal) =>
    addressedPage address ordinal page.frame.header.start page.start.slots (atoms convert page.decoded)

def tape (convert : α → Payload) (address : Address) (span : Footer.Span) (observed : PlainLeaf.Chunk.Observation α) :
    Tape Payload :=
  ⟨(addressed convert address observed).toArray, ⟨address, observed.pages.length, span.stop, observed.stop.slots⟩⟩

def OriginalBoundary (convert : α → Payload) (address : Address) (span : Footer.Span)
    (observed : PlainLeaf.Chunk.Observation α) : Boundary → Prop
  | .slot point =>
    ∃ page ordinal localSlot atom, observed.pages[ordinal]? = some page ∧
      (atoms convert page.decoded)[localSlot]? = some atom ∧
      point = ⟨address, ordinal, page.frame.header.start, page.start.slots + localSlot⟩
  | .end point =>
    point = ⟨address, observed.pages.length, span.stop, observed.stop.slots⟩

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain
