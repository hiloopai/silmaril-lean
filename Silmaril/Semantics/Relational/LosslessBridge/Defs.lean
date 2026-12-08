module

public import Silmaril.Semantics.Relational.FormatRelation.Defs
public import Silmaril.Formats.Compression.Lossless.Core

/-! # Fixed-byte bridges for lawful table encodings

`FormatRelation` uses the repository's structured `Formats.Bytes`, while
`Lossless.Rel` uses its list-of-octets view.  These adapters change only that
representation.  They are inverse on the nose up to the existing
`Bytes.ofList_toList` and `Bytes.toList_ofList` equalities.

The relation must be lawful before it can be packaged as `Lossless`.  A
reader relation is therefore a scoped adapter when its reader and limits are
fixed.  It does not define an independent format wire judgment.
-/

@[expose] public section

namespace Silmaril.Relational.FormatRelation

universe u

open Silmaril.Formats
open Silmaril.Formats.Compression

variable {Table : Type u}

/-- A whole-byte relation is lawful when one byte string has at most one table. -/
def Lawful (relation : FormatRelation Table) : Prop :=
  ∀ {bytes table table'}, relation bytes table → relation bytes table' → table = table'

/-- Forget the structured byte wrapper and expose a lawful relation as a code. -/
def toLossless (relation : FormatRelation Table) (lawful : Lawful relation) : Lossless Table :=
  ⟨fun stored table => relation (Bytes.ofList stored) table, by
    intro table table' stored left right
    exact lawful left right⟩

/-- Reinsert the structured byte wrapper around a lawful code relation. -/
def ofLossless (code : Lossless Table) : FormatRelation Table :=
  fun bytes table => code.rel bytes.toList table

/-- The lawful relations that are exactly the carrier of `Lossless`. -/
def LawfulEncoding (Table : Type u) := {relation : FormatRelation Table // Lawful relation}

/-- Package a lawful `FormatRelation` for the bridge equivalence. -/
def lawfulEncoding (relation : FormatRelation Table) (lawful : Lawful relation) :
    LawfulEncoding Table := ⟨relation, lawful⟩

end Silmaril.Relational.FormatRelation
