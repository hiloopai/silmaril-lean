module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
public import Init.Data.List.MapIdx
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Densify.Catalog

/-! # Densifying a checked vocabulary

Replace each natural ID by its zero-based position in catalog row order.
The new catalog keeps every row and compiles it with the same two byte tries.
The maps use list search and indexed list access, with no allocation indexed
by the largest sparse ID. Callers can compile the dense vocabulary once and
reuse it for byte lookup and decoding.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open Proofs.Formats.Tokenization.Vocabulary.Densify

namespace Catalog

/-- Keep row order and assign each row its zero-based position as its natural ID. -/
def densify (catalog : Catalog) : Catalog where
  rows := catalog.rows.mapIdx fun i entry => (i, entry.2)
  uniqueIds := by exact dense_ids catalog.rows
  uniqueOrdinary := by
    rw [dense_keys]
    exact catalog.uniqueOrdinary
  uniqueSpecial := by
    rw [dense_keys]
    exact catalog.uniqueSpecial

end Catalog

namespace Compiled

/-- Compile the catalog with IDs reassigned in row order. -/
def densify (v : Compiled) : Compiled := compile v.catalog.densify

/-- Find the dense position of an original ID, or `none` for an absent ID. -/
def toDenseNat? (v : Compiled) (id : Nat) : Option Nat :=
  v.catalog.rows.findIdx? fun entry => entry.1 == id

/-- Recover the original ID at a dense position, or `none` outside the row range. -/
def fromDenseNat? (v : Compiled) (n : Nat) : Option Nat :=
  v.catalog.rows[n]?.map Prod.fst

/-- Carry a checked original ID to its checked ID in the dense vocabulary. -/
def toDense (v : Compiled) (id : v.Id) : v.densify.Id :=
  let present : (v.toDenseNat? id.erase).isSome := by
    exact position_present v.catalog id
  let n := (v.toDenseNat? id.erase).get present
  ⟨n, by
    exact (dense_present v.catalog v.catalog.densify rfl n).mpr
      (position_lt (Option.some_get present).symm)⟩

/-- Recover the checked original ID from a checked dense ID. -/
def fromDense (v : Compiled) (id : v.densify.Id) : v.Id :=
  let entry := v.catalog.rows[id.val]'(by
    exact (dense_present v.catalog v.catalog.densify rfl id.val).mp id.property)
  ⟨entry.1, List.lookup_isSome_iff.mpr ⟨entry, List.getElem_mem .., beq_self_eq_true _⟩⟩

end Compiled

end Silmaril.Formats.Tokenization.Vocabulary

end
