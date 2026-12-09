module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Index

public section

namespace Silmaril.Formats.Tokenization.Vocabulary

namespace Catalog

theorem row?_eq_some_iff {catalog : Catalog} {id : Nat} {row : Row} :
    catalog.row? id = some row ↔ (id, row) ∈ catalog.rows :=
  Proofs.Formats.Tokenization.Vocabulary.rowNat_iff

theorem create?_eq_some_iff {catalog : Catalog} {n : Nat} {id : catalog.Id} :
    catalog.create? n = some id ↔ n = id.erase :=
  Proofs.Formats.Tokenization.Vocabulary.create_eq_some_iff

@[simp] theorem create?_erase {catalog : Catalog} (id : catalog.Id) :
    catalog.create? id.erase = some id :=
  create?_eq_some_iff.mpr rfl

theorem create?_eq_none_iff (catalog : Catalog) (id : Nat) :
    catalog.create? id = none ↔ catalog.row? id = none := by
  cases h : catalog.row? id <;> simp [create?, h]

end Catalog

namespace Compiled

theorem row?_erase (v : Compiled) (id : v.Id) :
    v.row? (Catalog.Id.erase id) = some (v.row id) :=
  (Option.some_get id.property).symm

/-- Qualified trie lookup is exact for the row-based spelling relation. -/
theorem lookup?_eq_some_iff {v : Compiled} {kind : Kind} {bytes : Bytes} {id : v.Id} :
    v.lookup? kind bytes = some id ↔ v.family kind id bytes :=
  Proofs.Formats.Tokenization.Vocabulary.lookup_iff

/-- With a unique byte denotation, lookup via the carrier agrees on every spelling. -/
theorem lookupBytesLike?_eq {α : Type} [BytesLike α] [BytesLike.BytesToList α]
    [BytesLike.Functional α] (v : Compiled) (kind : Kind) {input : α} {bytes : Bytes}
    (h : BytesLike.denote input bytes) : v.lookupBytesLike? kind input = v.lookup? kind bytes :=
  congrArg (v.lookup? kind) (BytesLike.functional input _ _ (BytesLike.BytesToList.sound input) h)

/-- The natural payload indexes precisely the row spelling the queried key in this namespace. -/
theorem lookupNat?_eq_some_iff {v : Compiled} {kind : Kind} {bytes : Bytes} {id : Nat} :
    v.lookupNat? kind bytes = some id ↔ v.row? id = some (.spelled kind bytes) :=
  Proofs.Formats.Tokenization.Vocabulary.lookupNat_iff

theorem lookupNat?_rows_iff {v : Compiled} {kind : Kind} {bytes : Bytes} {id : Nat} :
    v.lookupNat? kind bytes = some id ↔ (id, .spelled kind bytes) ∈ v.catalog.rows :=
  lookupNat?_eq_some_iff.trans Catalog.row?_eq_some_iff

/-- Exact lookup gives the same typed ID whether done directly or through a natural ID. -/
theorem lookupNat?_create? (v : Compiled) (kind : Kind) (bytes : Bytes) :
    (v.lookupNat? kind bytes).bind v.create? = v.lookup? kind bytes :=
  Proofs.Formats.Tokenization.Vocabulary.lookup_create v kind bytes

theorem decodeNat?_erase (v : Compiled) (kind : Kind) (id : v.Id) :
    v.decodeNat? kind (Catalog.Id.erase id) = v.decode? kind id := by
  rw [decodeNat?, row?_erase]
  rfl

theorem decodeNat?_eq_some_iff {v : Compiled} {kind : Kind} {id : Nat} {bytes : Bytes} :
    v.decodeNat? kind id = some bytes ↔ v.row? id = some (.spelled kind bytes) :=
  Proofs.Formats.Tokenization.Vocabulary.decodeNat_iff

@[simp] theorem erase_embed {small large : Compiled} (h : small.Included large) (id : small.Id) :
    Catalog.Id.erase (embed h id) = Catalog.Id.erase id := rfl

theorem decode?_embed {small large : Compiled} (h : small.Included large)
    (kind : Kind) (id : small.Id) :
    large.decode? kind (embed h id) = small.decode? kind id :=
  Proofs.Formats.Tokenization.Vocabulary.decode_embed h kind id

/-- An inclusion preserves successful exact queries in either namespace. -/
theorem lookup?_embed {small large : Compiled} (h : small.Included large)
    {kind : Kind} {bytes : Bytes} {id : small.Id} (hit : small.lookup? kind bytes = some id) :
    large.lookup? kind bytes = some (embed h id) := by
  apply lookup?_eq_some_iff.mpr
  change large.decode? kind (embed h id) = some bytes
  exact (decode?_embed h kind id).trans (lookup?_eq_some_iff.mp hit)

end Compiled

end Silmaril.Formats.Tokenization.Vocabulary

end
