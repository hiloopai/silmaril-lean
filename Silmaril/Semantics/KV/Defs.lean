module

public import Mathlib.Order.Basic

/-! # Typed key–value store abstraction

A reusable, representation-independent typed KV model. The design separates:

* **Codec**: a pair of encode/decode functions between a logical key type `K`
  and a physical representation type `B`. The round-trip law `decode (encode k)
  = some k` is a separate predicate, not baked into the structure, so the same
  `Codec` can be used both before and after validation is established.

* **OrdCodec**: a codec enriched with a comparator on the physical
  representation. The agreement law asserts that the comparator on encoded
  keys agrees with the logical `LinearOrder`, connecting physical sort order
  to logical sort order.

* **KVSpec**: an abstraction function (`contents`) from a physical
  representation type `Rep` to the logical partial map `K → Option V`, plus a
  well-formedness predicate on representations.

* **KVLookup**: a `KVSpec` together with a concrete `lookup` operation whose
  correctness is proved on well-formed representations.

* **KVMutable**: extends `KVLookup` with insert and delete operations, each
  with hit, frame, and preservation laws.

* **KVRange**: a scan operation returning ordered entries in a half-open
  interval, correct against the logical contents on well-formed reps.

* **Multimap**: addresses duplicate projected keys (e.g. non-unique SQL index
  columns) by mapping each projected key to a list of locators. The
  flattening to a plain map via a compound key is explicit.

None of these depend on pages, B-trees, or SQLite. The B-tree and
SparseMap instances connect them to those models.

## Design notes

* **Class only for lawful operations.** `Codec` and `OrdCodec` are structures
  (data). `KVSpec`, `KVLookup`, `KVMutable`, `KVRange` are structures
  bundling the operations with their laws, following the pattern of
  `StorageSeam`.

* **Partial validation vs total lookup.** `Codec.decode` is partial (`→ Option
  K`), distinguishing invalid bytes from a valid key's absence:
  `decode b = none` means `b` is not a valid encoding, while `contents r k =
  none` means key `k` is absent from the store.

* **Codec is not a class.** Multiple encodings of the same key type are
  common (varint vs fixed-width, collation-sensitive vs binary). Passing the
  codec explicitly avoids instance diamonds and lets the same `K` serve in
  different stores with different encodings.
-/

@[expose] public section

namespace Silmaril.Semantics.KV

universe u v w

/-! ## Codec -/

/-- A codec between a logical type `α` and a physical representation type `β`.
No laws are imposed at the structure level; `Codec.RoundTrip` and
`Codec.Injective` are separate predicates. -/
structure Codec (α : Type u) (β : Type v) where
  /-- Encode a logical value to its physical representation. -/
  encode : α → β
  /-- Decode a physical representation to a logical value, or `none` for
  invalid bytes. -/
  decode : β → Option α

namespace Codec

variable {α : Type u} {β : Type v}

/-- The codec round-trips: decoding an encoded value recovers the original. -/
def RoundTrip (c : Codec α β) : Prop :=
  ∀ a, c.decode (c.encode a) = some a

/-- The encoder is injective: distinct logical values have distinct encodings. -/
def Injective (c : Codec α β) : Prop :=
  Function.Injective c.encode

/-- The identity codec. -/
def id : Codec α α where
  encode := _root_.id
  decode := some

/-- Compose two codecs. The intermediate type `β` is hidden. -/
def comp {γ : Type w} (c₁ : Codec α β) (c₂ : Codec β γ) : Codec α γ where
  encode := c₂.encode ∘ c₁.encode
  decode g := c₂.decode g |>.bind c₁.decode

end Codec

/-! ## Ordered codec -/

/-- A codec enriched with a comparator on the physical representation.
The comparator may be meaningful even when `decode` returns `none`, but the
agreement law (`OrdCodec.Agrees`) only constrains it on the image of
`encode`. -/
structure OrdCodec (K : Type u) (B : Type v) [LinearOrder K] extends Codec K B where
  /-- Compare two physical representations. -/
  cmp : B → B → Ordering

namespace OrdCodec

variable {K : Type u} {B : Type v} [inst : LinearOrder K]

/-- The comparator on encoded keys agrees with the logical order. -/
def Agrees (c : OrdCodec K B) : Prop :=
  ∀ k₁ k₂ : K, c.cmp (c.encode k₁) (c.encode k₂) = compare k₁ k₂

/-- Full lawfulness: round-trip, injectivity, and comparison agreement. -/
structure Lawful (c : OrdCodec K B) : Prop where
  roundTrip : c.toCodec.RoundTrip
  injective : c.toCodec.Injective
  agrees : c.Agrees

end OrdCodec

/-! ## KV specification -/

/-- A KV specification: an abstraction function from a representation type
`Rep` to a logical partial map `K → Option V`, together with a
well-formedness predicate. No operations are required at this level. -/
structure KVSpec (Rep : Type w) (K : Type u) (V : Type v) where
  /-- The logical content of a representation. -/
  contents : Rep → K → Option V
  /-- Well-formedness of the representation. -/
  wf : Rep → Prop

namespace KVSpec

variable {Rep : Type w} {K : Type u} {V : Type v}

/-- Two well-formed representations are equivalent when they have the same
logical contents. -/
def Equiv (spec : KVSpec Rep K V) (r₁ r₂ : Rep) : Prop :=
  spec.wf r₁ ∧ spec.wf r₂ ∧ ∀ k, spec.contents r₁ k = spec.contents r₂ k

end KVSpec

/-! ## KV lookup -/

/-- A KV store with a lookup operation proved correct against the logical
contents. The lookup may differ from `contents` on ill-formed
representations, but on well-formed ones they agree. -/
structure KVLookup (Rep : Type w) (K : Type u) (V : Type v)
    extends KVSpec Rep K V where
  /-- Look up a key in the representation. -/
  lookup : Rep → K → Option V
  /-- Lookup is correct on well-formed representations. -/
  lookup_correct : ∀ r, wf r → ∀ k, lookup r k = contents r k

/-! ## KV mutation -/

/-- A mutable KV store: insert and delete with hit, frame, and preservation
laws. Each law requires the pre-state to be well-formed; the operations are
unconstrained on ill-formed states. -/
structure KVMutable (Rep : Type w) (K : Type u) (V : Type v) [DecidableEq K]
    extends KVLookup Rep K V where
  /-- Insert a key–value pair. -/
  insert : Rep → K → V → Rep
  /-- Delete a key. -/
  delete : Rep → K → Rep
  /-- Insert stores the value at the key. -/
  insert_hit : ∀ r, wf r → ∀ k v, contents (insert r k v) k = some v
  /-- Insert preserves every other key. -/
  insert_frame : ∀ r, wf r → ∀ k v k', k' ≠ k →
    contents (insert r k v) k' = contents r k'
  /-- Insert preserves well-formedness. -/
  insert_wf : ∀ r, wf r → ∀ k v, wf (insert r k v)
  /-- Delete removes the key. -/
  delete_hit : ∀ r, wf r → ∀ k, contents (delete r k) k = none
  /-- Delete preserves every other key. -/
  delete_frame : ∀ r, wf r → ∀ k k', k' ≠ k →
    contents (delete r k) k' = contents r k'
  /-- Delete preserves well-formedness. -/
  delete_wf : ∀ r, wf r → ∀ k, wf (delete r k)

/-! ## Range scan -/

/-- A range-query operation on an ordered KV store. The scan returns
entries in key order over a half-open interval. -/
structure KVRange (Rep : Type w) (K : Type u) (V : Type v) [LinearOrder K]
    extends KVSpec Rep K V where
  /-- Scan entries in `(lower, upper]`. `none` endpoints are unbounded. -/
  scan : Rep → Option K → Option K → List (K × V)
  /-- Scanned entries are ordered. -/
  scan_ordered : ∀ r, wf r → ∀ lo hi,
    (scan r lo hi).Pairwise (fun l r => l.1 < r.1)
  /-- Every scanned entry is in the contents and in range. -/
  scan_sound : ∀ r, wf r → ∀ lo hi entry,
    entry ∈ scan r lo hi →
      contents r entry.1 = some entry.2 ∧
      (∀ bound, lo = some bound → bound < entry.1) ∧
      (∀ bound, hi = some bound → entry.1 ≤ bound)
  /-- Every in-range entry in the contents is scanned. -/
  scan_complete : ∀ r, wf r → ∀ lo hi k v,
    contents r k = some v →
    (∀ bound, lo = some bound → bound < k) →
    (∀ bound, hi = some bound → k ≤ bound) →
    (k, v) ∈ scan r lo hi

/-! ## Multimap for duplicate projected keys

SQL indexes on non-unique columns map a projected key to multiple rows.
The KV abstraction handles this in two ways:

1. **Compound key**: the physical key is `(projected_key, rowid)`, which is
   unique. `KVLookup` applies directly.

2. **Multimap**: a projected key maps to a list of `(Locator × V)` pairs.
   The flattening is explicit. -/

/-- A multimap: each key maps to zero or more `(Locator × V)` entries.
Locators disambiguate entries with the same projected key (e.g. rowid in a
SQL index). -/
structure Multimap (K : Type u) (Locator : Type v) (V : Type w) where
  /-- The entries at a projected key, ordered by locator. -/
  entries : K → List (Locator × V)

namespace Multimap

variable {K : Type u} {Locator : Type v} {V : Type w}

/-- Look up a specific entry by projected key and locator. -/
def lookup? [DecidableEq Locator] (m : Multimap K Locator V) (k : K) (loc : Locator) :
    Option V :=
  (m.entries k).lookup loc

/-- Flatten a multimap to a plain map on compound keys. -/
def flatten [DecidableEq Locator] (m : Multimap K Locator V) :
    (K × Locator) → Option V :=
  fun (k, loc) => m.lookup? k loc

end Multimap

/-- A KV store whose contents factor through a multimap. The compound key
`(K × Locator)` makes each entry unique; the projected-key view groups
entries by their SQL column value. -/
structure MultimapKV (Rep : Type w) (K : Type u) (Locator : Type v) (V : Type v)
    [DecidableEq Locator] where
  /-- The projected-key multimap contents. -/
  multiContents : Rep → Multimap K Locator V
  /-- Well-formedness of the representation. -/
  wf : Rep → Prop
  /-- Locators within each key bucket are unique. -/
  locators_unique : ∀ r, wf r → ∀ k,
    ((multiContents r).entries k).Pairwise (fun l r => l.1 ≠ r.1)

/-! ## Codec-mediated lookup

A codec-mediated KV lookup operates on encoded keys `B` and produces
encoded values `C`, with correspondence to a logical `KVSpec K V` through
key and value codecs.

### Invalid decoding vs absence

`rawLookup : Rep → B → Option C` returns `none` both for byte keys that
are not valid encodings and for valid keys that are absent. At the raw
level this is intentional: the physical store does not inspect validity.

The API makes the distinction explicit in two ways:

1. **`decodedLookup`** decodes the byte key first, then looks up the
   logical key. It returns a `RawLookupResult` that separates
   `.invalidKey` from `.absent k` from `.found k v`.

2. **`FullSpec`** is a stronger contract on `rawLookup` covering all
   decodable byte keys (not just the image of `encode`). Under
   `FullSpec`, if `decode b = some k` and `rawLookup r b = none` then
   `contents r k = none` — the key is genuinely absent, not garbled. -/

/-- The result of a decoded lookup, distinguishing invalid encodings
from absent keys from found entries. -/
inductive RawLookupResult (K : Type u) (V : Type v) where
  /-- The byte key does not decode to a valid logical key. -/
  | invalidKey : RawLookupResult K V
  /-- The byte key decodes to `k`, but `k` is absent from the store. -/
  | absent (k : K) : RawLookupResult K V
  /-- The byte key decodes to `k`, which maps to `v`. -/
  | found (k : K) (v : V) : RawLookupResult K V

/-- A codec-mediated KV store: physical lookup on encoded keys and values,
with a logical `KVSpec` and codecs connecting the two layers. -/
structure CodecKV (Rep : Type w) (K : Type u) (V : Type v) (B : Type u) (C : Type v) where
  /-- The logical specification. -/
  spec : KVSpec Rep K V
  /-- Key codec. -/
  keyCodec : Codec K B
  /-- Value codec. -/
  valCodec : Codec V C
  /-- Physical lookup on encoded keys, returning encoded values. -/
  rawLookup : Rep → B → Option C
  /-- Physical lookup agrees with logical lookup through the codecs on
  well-formed representations and valid encoded keys. -/
  rawLookup_correct : ∀ r, spec.wf r → ∀ k,
    rawLookup r (keyCodec.encode k) =
      (spec.contents r k).map valCodec.encode

namespace CodecKV

variable {Rep : Type w} {K : Type u} {V : Type v} {B : Type u} {C : Type v}

/-- Decoded lookup: decode the byte key, then consult the logical contents.
Correctly distinguishes invalid encodings from absent keys.

This function uses the **logical** contents, not `rawLookup`; it is a
specification function for characterizing what a correct answer should be.
On well-formed reps with `FullSpec`, it agrees with the decode-then-rawLookup
chain. -/
def decodedLookup (ckv : CodecKV Rep K V B C) (r : Rep) (b : B) :
    RawLookupResult K V :=
  match ckv.keyCodec.decode b with
  | none => .invalidKey
  | some k =>
    match ckv.spec.contents r k with
    | none => .absent k
    | some v => .found k v

/-- A stronger specification for `rawLookup` covering all decodable byte
keys, not just the image of `encode`. This is the contract needed when
the byte-level store may be queried with externally-constructed keys
(e.g., from a B-tree comparator scan or cross-index lookup).

Under `FullSpec`, `rawLookup r b = none` with `decode b = some k` implies
`contents r k = none` — the key is genuinely absent, not garbled bytes. -/
structure FullSpec (ckv : CodecKV Rep K V B C) : Prop where
  /-- Raw lookup agrees with contents for every decodable key. -/
  rawLookup_decode : ∀ r, ckv.spec.wf r → ∀ b k,
    ckv.keyCodec.decode b = some k →
    ckv.rawLookup r b = (ckv.spec.contents r k).map ckv.valCodec.encode

end CodecKV

/-! ## Ordered contents

An ordered-contents KV store: the logical contents are witnessed by an
entry list that is strictly ordered by key. This structure characterizes
the logical ordered map regardless of physical origin — it does not
assert any page-level or storage-level backing.

The B-tree model is one instance. A decoded physical tree whose full
record key is `(ProjectedKey × Locator)` is another; the full record
key makes each entry unique even when the projected key is not.

The ordered-contents seam is the generic target for any representation
that provides ordered entries, including decoded SQLite index trees
with compound record keys. -/

/-- An ordered-contents KV store: the contents are witnessed by a
strictly ordered entry list. The `contents_mem` field gives the
definitive membership↔contents equivalence, avoiding dependence on
`List.lookup` direction lemmas.

The full record key pattern: when `K = (ProjectedKey × Locator)`, each
entry has a compound key that is unique even when the projected key is
not. This models decoded index entries — the structure is generic and
does not assert any page-level or storage-level backing. -/
structure OrderedContents (Rep : Type w) (K : Type u) (V : Type v)
    [LinearOrder K] extends KVSpec Rep K V where
  /-- The ordered entry list witnessing the contents. -/
  orderedEntries : Rep → List (K × V)
  /-- The entry list is strictly ordered by key. -/
  entries_ordered : ∀ r, wf r →
    (orderedEntries r).Pairwise (fun a b => a.1 < b.1)
  /-- The contents function agrees with membership in the entry list.
  This is the definitive bridge between the partial-map view and the
  list view. -/
  contents_mem : ∀ r, wf r → ∀ k v,
    contents r k = some v ↔ (k, v) ∈ orderedEntries r

/-! ## Default-instance class

For representations with one unambiguous canonical KV instance. This is
a thin convenience wrapper — the explicit structures remain the primary
API and are preferred when multiple codecs, comparators, or value
projections exist for the same representation. -/

/-- Optional class wrapping `KVLookup` for representations with a single
canonical instance. Use explicit structures when multiple instances are
possible (e.g., different codecs or comparators for the same `Rep`). -/
class HasKVLookup (Rep : Type w) (K : Type u) (V : Type v) where
  /-- The canonical lookup instance. -/
  kvLookup : KVLookup Rep K V

end Silmaril.Semantics.KV
