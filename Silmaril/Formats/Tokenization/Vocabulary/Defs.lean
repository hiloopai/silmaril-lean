module

public import Silmaril.Formats.Tokenization.Literal.Defs
public import Silmaril.Prelude.Bytes.Like

/-! # Byte vocabularies

A catalog assigns rows to sparse natural IDs. A spelled row carries one byte
key in one namespace. Each namespace has its own trie, so an ordinary and a
special row may use the same bytes. Both tries accept empty keys. A row with
no spelling belongs to the catalog and has a typed ID.

Compiling a checked catalog builds the two typed tries once. Lookups use the
whole key. Row lookup and natural ID creation use the catalog's association list.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open Literal (ByteTrie SparseTrie)

inductive Kind where
  | ordinary
  | special
  deriving DecidableEq, Repr

inductive Row where
  | unspelled
  | spelled (kind : Kind) (bytes : Bytes)
  deriving DecidableEq, Repr

/-- The spelling in the requested namespace, if the row has one. -/
def Row.spelling? (row : Row) (kind : Kind) : Option Bytes :=
  match row with
  | .unspelled => none
  | .spelled k bytes => if k = kind then some bytes else none

/-- The spelling/ID association list in a single namespace, in row order. -/
def spellingEntries (rows : List (Nat × Row)) (kind : Kind) : List (Bytes × Nat) :=
  rows.filterMap fun (id, row) => (row.spelling? kind).map (·, id)

structure Catalog where
  rows : List (Nat × Row)
  uniqueIds : (rows.map Prod.fst).Nodup
  uniqueOrdinary : ((spellingEntries rows .ordinary).map Prod.fst).Nodup
  uniqueSpecial : ((spellingEntries rows .special).map Prod.fst).Nodup

namespace Catalog

/-- Check uniqueness of IDs and of spelling keys within each namespace. -/
def check? (rows : List (Nat × Row)) : Option Catalog :=
  if h : (rows.map Prod.fst).Nodup ∧
      ((spellingEntries rows .ordinary).map Prod.fst).Nodup ∧
      ((spellingEntries rows .special).map Prod.fst).Nodup then
    some ⟨rows, h.1, h.2.1, h.2.2⟩
  else none

/-- A missing ID yields `none`. A present row can be unspelled. -/
def row? (catalog : Catalog) (id : Nat) : Option Row :=
  catalog.rows.lookup id

/-- A natural ID checked against this catalog. -/
abbrev Id (catalog : Catalog) := {id : Nat // (catalog.row? id).isSome}

/-- Create a typed ID for any present row, including an unspelled one. -/
def create? (catalog : Catalog) (id : Nat) : Option catalog.Id :=
  if h : (catalog.row? id).isSome then some ⟨id, h⟩ else none

def Id.erase {catalog : Catalog} (id : catalog.Id) : Nat := id.val

def row (catalog : Catalog) (id : catalog.Id) : Row :=
  (catalog.row? id.val).get id.property

/-- The typed entries used to build a trie. -/
def typedEntries (catalog : Catalog) (kind : Kind) : List (Bytes × catalog.Id) :=
  catalog.rows.attach.filterMap fun ⟨(id, row), h⟩ =>
    (row.spelling? kind).map fun bytes =>
      (bytes, ⟨id, List.lookup_isSome_iff.mpr ⟨(id, row), h, by simp⟩⟩)

end Catalog

/-- The compiled byte tries and their catalog. The equalities certify how
the executable indices were built and are erased at runtime. -/
structure Compiled where
  catalog : Catalog
  ordinaryTrie : ByteTrie catalog.Id
  specialTrie : ByteTrie catalog.Id
  ordinaryTrie_eq : ordinaryTrie = SparseTrie.ofEntries (catalog.typedEntries .ordinary)
  specialTrie_eq : specialTrie = SparseTrie.ofEntries (catalog.typedEntries .special)

namespace Compiled

def compile (catalog : Catalog) : Compiled :=
  ⟨catalog, SparseTrie.ofEntries (catalog.typedEntries .ordinary),
    SparseTrie.ofEntries (catalog.typedEntries .special), rfl, rfl⟩

/-- Build a vocabulary from rows if they pass the catalog checks. -/
def ofRows? (rows : List (Nat × Row)) : Option Compiled :=
  (Catalog.check? rows).map compile

abbrev Id (v : Compiled) := v.catalog.Id

def create? (v : Compiled) (id : Nat) : Option v.Id := v.catalog.create? id

def row? (v : Compiled) (id : Nat) : Option Row := v.catalog.row? id

def row (v : Compiled) (id : v.Id) : Row := v.catalog.row id

def trie (v : Compiled) : Kind → ByteTrie v.Id
  | .ordinary => v.ordinaryTrie
  | .special => v.specialTrie

def lookup? (v : Compiled) (kind : Kind) (bytes : Bytes) : Option v.Id :=
  (v.trie kind).lookup bytes

/-- Lookup through a byte carrier with a total sound byte projection. -/
def lookupBytesLike? {α : Type} [BytesLike α] [BytesLike.BytesToList α]
    (v : Compiled) (kind : Kind) (input : α) : Option v.Id :=
  v.lookup? kind (BytesLike.toByteList input)

def lookupNat? (v : Compiled) (kind : Kind) (bytes : Bytes) : Option Nat :=
  (v.lookup? kind bytes).map Catalog.Id.erase

/-- Read a typed row's spelling in the requested namespace. -/
def decode? (v : Compiled) (kind : Kind) (id : v.Id) : Option Bytes :=
  (v.row id).spelling? kind

def decodeNat? (v : Compiled) (kind : Kind) (id : Nat) : Option Bytes :=
  (v.row? id).bind (·.spelling? kind)

/-- The row-based spelling relation in a single namespace. -/
def family (v : Compiled) (kind : Kind) : Family v.Id :=
  fun id bytes => v.decode? kind id = some bytes

/-- An inclusion preserves every existing natural ID and its entire row. -/
def Included (small large : Compiled) : Prop :=
  ∀ ⦃id row⦄, small.row? id = some row → large.row? id = some row

/-- Carry a typed ID along a row-preserving inclusion. Its natural ID is unchanged. -/
def embed {small large : Compiled} (h : small.Included large) (id : small.Id) : large.Id :=
  ⟨id.val, Option.isSome_of_eq_some (h (Option.some_get id.property).symm)⟩

end Compiled

end Silmaril.Formats.Tokenization.Vocabulary

end
