module

public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Thms
public import Silmaril.Formats.Tokenization.Category.Defs
public import Mathlib.Data.Set.BooleanAlgebra

/-! # Vocabulary restrictions in a fixed catalog

A restriction selects typed IDs of a checked ambient catalog. The ambient catalog
fixes the full row at every selected ID, including unspelled rows, namespaces and
empty keys. This supplies compatibility for union. The set lattice orders
restrictions by inclusion, with union, intersection, all IDs and no IDs.

The parse relation keeps the ambient piece IDs and byte slices and requires
each piece's ID to be selected. Projecting to bytes alone can make two different
segmentations accept the same input. Deterministic policy agreement additionally
requires agreement on visited decisions, including lookup misses.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open CategoryTheory

/-- The set lattice of ID selections in one checked catalog. -/
abbrev Restriction (ambient : Catalog) := Set ambient.Id

namespace Restriction

variable {ambient : Catalog}

/-- Filter the ambient rows in their original order, keeping their IDs and contents. -/
def toCatalog (r : Restriction ambient) [DecidablePred (· ∈ r)] : Catalog :=
  let keep := fun entry : {entry // entry ∈ ambient.rows} =>
    let id : ambient.Id :=
      ⟨entry.val.1, List.lookup_isSome_iff.mpr ⟨entry.val, entry.property, by simp⟩⟩
    decide (id ∈ r)
  let rows := (ambient.rows.attach.filter keep).map Subtype.val
  have sub : rows.Sublist ambient.rows := by
    simpa only [List.attach_map_subtype_val] using
      (List.filter_sublist (p := keep) (l := ambient.rows.attach)).map Subtype.val
  { rows
    uniqueIds := (sub.map Prod.fst).nodup ambient.uniqueIds
    uniqueOrdinary := ((sub.filterMap _).map Prod.fst).nodup ambient.uniqueOrdinary
    uniqueSpecial := ((sub.filterMap _).map Prod.fst).nodup ambient.uniqueSpecial }

/-- Build the checked vocabulary for a decidable selection. -/
def compile (r : Restriction ambient) [DecidablePred (· ∈ r)] : Compiled :=
  Compiled.compile r.toCatalog

/-- The ambient segmentations whose pieces use only selected IDs. -/
def Parse (r : Restriction ambient) (pieces : List (Piece ambient.Id)) (input : Bytes) : Prop :=
  (Compiled.compile ambient).Parse pieces input ∧ ∀ piece ∈ pieces, piece.id ∈ r

end Restriction

namespace Compiled

/-- View a compiled vocabulary in one namespace as a token-family object. -/
def tokenFamObj (v : Compiled) (kind : Kind) : TokenFamObj := ⟨v.Id, v.family kind⟩

/-- Row inclusion induces a spelling-preserving map in either namespace. -/
def inclusionHom {small large : Compiled} (kind : Kind) (h : small.Included large) :
    small.tokenFamObj kind ⟶ large.tokenFamObj kind :=
  TokenFamObj.homMk (embed h) fun ⦃id _⦄ ht => (decode?_embed h kind id).trans ht

end Compiled

end Silmaril.Formats.Tokenization.Vocabulary

end
