module

public import Silmaril.Data.BytesTrie.Thms

/-!
# Keyword declarations

A `KeywordSet` separates the public support of a finite keyword declaration from
its lookup implementation.  The support is one canonical, sorted, duplicate-free
list of normalized byte strings.  The fast backend is a `BytesMap Nat` mapping
each normalized key to its zero-based canonical rank; membership and map lookup
are derived from that indexed backend rather than from a separately editable
table.

Case-insensitive declarations use ASCII-only folding: `A`-`Z` become `a`-`z` and
any byte outside ASCII makes recognition invalid.  There is intentionally no
Unicode case folding.  `String` APIs recognize the string's exact UTF-8 bytes;
raw `List UInt8` and `ByteArray` APIs do not decode UTF-8 and therefore define
non-UTF-8 behavior directly at the byte level.  Exact-token recognition consumes
the whole byte string; prefix classification is a separate API so callers cannot
accept by prefix by accident.
-/

@[expose] public section

namespace Silmaril.Data.Keyword

universe u

/-- Raw bytes used by keyword recognizers. -/
abbrev Bytes := List UInt8

/-- UTF-8 bytes of a Lean string, exposed so string and byte recognizers share
one boundary. -/
def stringBytes (s : String) : Bytes :=
  s.toUTF8.data.toList

/-- Lexicographic comparison of byte strings by numeric byte value. -/
def compareBytes : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then .lt
    else if b.toNat < a.toNat then .gt
    else compareBytes as bs

/-- Strict byte lexicographic order, as a reducible Boolean proposition suitable
for `by decide` certificates. -/
def byteLexLt (a b : Bytes) : Bool :=
  compareBytes a b == .lt

/-- Insert into a sorted list of byte strings, dropping exact duplicates. -/
def insertSortedDedup (x : Bytes) : List Bytes → List Bytes
  | [] => [x]
  | y :: ys =>
    match compareBytes x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: insertSortedDedup x ys

/-- Canonical sort-and-deduplicate operation for byte supports. -/
def canonicalize (xs : List Bytes) : List Bytes :=
  xs.foldr insertSortedDedup []

/-- Case policy for normalizing candidate tokens before lookup. -/
inductive AsciiCase where
  /-- No case folding: raw bytes are matched exactly. -/
  | sensitive
  /-- Fold ASCII `A`-`Z` to `a`-`z`; reject non-ASCII bytes rather than applying
  Unicode case folding. -/
  | insensitive
  deriving DecidableEq, Repr

/-- ASCII lowercase for one byte.  Non-ASCII bytes are returned unchanged; use
`normalizeByte?` for the policy that rejects them. -/
def asciiLowerByte (b : UInt8) : UInt8 :=
  if 0x41 ≤ b.toNat && b.toNat ≤ 0x5A then UInt8.ofNat (b.toNat + 32) else b

/-- Normalize one byte under a policy.  Case-insensitive mode is ASCII-only and
returns `none` on bytes outside `0x00`-`0x7f`. -/
def normalizeByte? : AsciiCase → UInt8 → Option UInt8
  | .sensitive, b => some b
  | .insensitive, b =>
    if b.toNat < 0x80 then some (asciiLowerByte b) else none

/-- Normalize a raw byte string under a policy. -/
def normalizeBytes? (policy : AsciiCase) : Bytes → Option Bytes
  | [] => some []
  | b :: bs => do
    let b' ← normalizeByte? policy b
    let bs' ← normalizeBytes? policy bs
    some (b' :: bs')

/-- Normalize a Lean string by first taking its exact UTF-8 bytes. -/
def normalizeString? (policy : AsciiCase) (s : String) : Option Bytes :=
  normalizeBytes? policy (stringBytes s)

/-- Exact normalization is total and leaves raw bytes unchanged. -/
theorem normalizeBytes?_sensitive (bs : Bytes) :
    normalizeBytes? .sensitive bs = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [normalizeBytes?, normalizeByte?, ih]

/-- A conditional relation useful when comparing policies.  This is deliberately
not a blanket equivalence between exact and ASCII-insensitive lookup. -/
theorem normalizeBytes?_sensitive_eq_insensitive_of_eq {bs normalized : Bytes}
    (_h : normalizeBytes? .insensitive bs = some normalized) :
    normalizeBytes? .sensitive normalized = some normalized :=
  normalizeBytes?_sensitive normalized

/-- A small helper missing from this toolchain's imported list API. -/
private theorem idxOf_lt_length_of_mem {α} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → List.idxOf x xs < xs.length
  | [], h => by cases h
  | y :: ys, h => by
    rw [List.idxOf_cons]
    split
    · simp
    · rename_i hne
      simp only [List.length_cons]
      apply Nat.succ_lt_succ
      simp only [List.mem_cons] at h
      rcases h with hxy | hmem
      · subst hxy
        simp at hne
      · exact idxOf_lt_length_of_mem hmem

/-- In a duplicate-free list, the canonical rank of the element at `i` is `i`. -/
private theorem idxOf_getElem_of_nodup {α} [BEq α] [LawfulBEq α] {xs : List α}
    (hnodup : xs.Nodup) (i : Fin xs.length) :
    List.idxOf xs[i] xs = i.val := by
  have hmem : xs[i] ∈ xs := List.getElem_mem i.isLt
  have hidxlt : List.idxOf xs[i] xs < xs.length := idxOf_lt_length_of_mem hmem
  have hget : xs[List.idxOf xs[i] xs] = xs[i] := List.getElem_idxOf hidxlt
  exact (hnodup.getElem_inj (hi := hidxlt) (hj := i.isLt)).mp hget

/-- The rank specification for a canonical key list. -/
def rankSpec (keys : List Bytes) (bs : Bytes) : Option Nat :=
  if bs ∈ keys then some (keys.idxOf bs) else none

/-- A canonical byte support as a sorted, duplicate-free list plus a derived
rank-indexed byte-trie backend.  Equality of this structure is representation
equality; `rankNat?_eq_of_keys_eq` states the stable-rank property for supports
with the same canonical key list. -/
structure Support where
  keys : List Bytes
  sorted : keys.Pairwise (fun a b => byteLexLt a b = true)
  nodup : keys.Nodup
  rankBackend : Silmaril.Data.BytesMap Nat
  exactRank : ∀ bs, rankBackend.find? bs = rankSpec keys bs
  rankSound : ∀ bs n, rankBackend.find? bs = some n → ∃ h : n < keys.length, keys[n] = bs
  rankComplete : ∀ i : Fin keys.length, rankBackend.find? keys[i] = some i.val

namespace Support

/-- Build the fast rank backend from the canonical support list. -/
def rankBackendOfKeys (keys : List Bytes) : Silmaril.Data.BytesMap Nat :=
  ⟨(Silmaril.Data.BytesTrie.empty.alterAll keys fun key => some (keys.idxOf key)),
    Silmaril.Data.BytesTrie.canon_alterAll Silmaril.Data.BytesTrie.canon_empty keys
      (fun key => some (keys.idxOf key))⟩

/-- The rank backend produced from `keys` recognizes exactly those keys and
returns their zero-based canonical rank. -/
theorem rankBackendOfKeys_exact (keys : List Bytes) (bs : Bytes) :
    (rankBackendOfKeys keys).find? bs = rankSpec keys bs := by
  simp [rankBackendOfKeys, rankSpec, Silmaril.Data.BytesMap.find?,
    Silmaril.Data.BytesTrie.find?_empty,
    Silmaril.Data.BytesTrie.find?_alterAll Silmaril.Data.BytesTrie.canon_empty.wf keys
      (fun key => some (keys.idxOf key)) bs]

/-- Constructor used by declarations and the macro: proofs certify the support;
the rank backend is derived. -/
def ofKeys (keys : List Bytes)
    (sorted : keys.Pairwise (fun a b => byteLexLt a b = true))
    (nodup : keys.Nodup) : Support where
  keys := keys
  sorted := sorted
  nodup := nodup
  rankBackend := rankBackendOfKeys keys
  exactRank := rankBackendOfKeys_exact keys
  rankSound := by
    intro bs n h
    rw [rankBackendOfKeys_exact, rankSpec] at h
    by_cases hm : bs ∈ keys
    · simp [hm] at h
      cases h
      have hlt : keys.idxOf bs < keys.length := idxOf_lt_length_of_mem hm
      exact ⟨hlt, List.getElem_idxOf hlt⟩
    · simp [hm] at h
  rankComplete := by
    intro i
    rw [rankBackendOfKeys_exact, rankSpec]
    by_cases hmem : keys[i] ∈ keys
    · simp
      exact idxOf_getElem_of_nodup nodup i
    · exact False.elim (hmem (List.getElem_mem i.isLt))

/-- Exact normalized-byte rank as a `Nat`.  Ranks are zero-based positions in
`support.keys`, sorted lexicographically by normalized bytes. -/
def rankNat? (support : Support) (bs : Bytes) : Option Nat :=
  support.rankBackend.find? bs

/-- Exact normalized-byte rank as a bounded index into `support.keys`. -/
def rank? (support : Support) (bs : Bytes) : Option (Fin support.keys.length) :=
  match support.rankNat? bs with
  | none => none
  | some n => if h : n < support.keys.length then some ⟨n, h⟩ else none

/-- Key at a canonical rank. -/
def keyAt (support : Support) (i : Fin support.keys.length) : Bytes :=
  support.keys[i]

/-- Exact normalized-byte membership. -/
def contains (support : Support) (bs : Bytes) : Bool :=
  (support.rankNat? bs).isSome

/-- Support rank is specified by exact membership in the canonical key list. -/
theorem rankNat?_eq_spec (support : Support) (bs : Bytes) :
    support.rankNat? bs = rankSpec support.keys bs :=
  support.exactRank bs

/-- Support membership is exact in the canonical key list. -/
theorem contains_iff {support : Support} {bs : Bytes} :
    support.contains bs = true ↔ bs ∈ support.keys := by
  rw [contains, rankNat?_eq_spec, rankSpec]
  by_cases h : bs ∈ support.keys <;> simp [h]

/-- A successful bounded rank points back to the queried key. -/
theorem keyAt_rank? {support : Support} {bs : Bytes} {i : Fin support.keys.length}
    (h : support.rank? bs = some i) : support.keyAt i = bs := by
  unfold rank? at h
  cases hr : support.rankNat? bs with
  | none => simp [hr] at h
  | some n =>
    by_cases hb : n < support.keys.length
    · simp [hr, hb] at h
      cases h
      exact (support.rankSound bs n hr).2
    · simp [hr, hb] at h

/-- Every canonical rank maps back to itself. -/
theorem rankNat?_keyAt (support : Support) (i : Fin support.keys.length) :
    support.rankNat? (support.keyAt i) = some i.val :=
  support.rankComplete i

/-- Every canonical rank maps back to itself as a bounded rank. -/
theorem rank?_keyAt (support : Support) (i : Fin support.keys.length) :
    support.rank? (support.keyAt i) = some i := by
  unfold rank?
  rw [rankNat?_keyAt]
  simp [i.isLt]

/-- A bounded rank exists exactly when the unbounded rank exists. -/
theorem rank?_isSome_eq_contains (support : Support) (bs : Bytes) :
    (support.rank? bs).isSome = support.contains bs := by
  unfold rank? contains
  cases hr : support.rankNat? bs with
  | none => simp
  | some n =>
    have hb : n < support.keys.length := (support.rankSound bs n hr).1
    simp [hb]

/-- The `Nat` rank is stable across representations with the same canonical key
list.  This covers insertion-order changes after normalization/canonicalization;
it intentionally says nothing about vocabulary changes. -/
theorem rankNat?_eq_of_keys_eq {a b : Support} (hkeys : a.keys = b.keys) (bs : Bytes) :
    a.rankNat? bs = b.rankNat? bs := by
  rw [a.rankNat?_eq_spec, b.rankNat?_eq_spec, hkeys]

/-- Implementation-independent equality of supports as exact-token recognizers. -/
def ExtEq (a b : Support) : Prop :=
  ∀ bs, a.contains bs = b.contains bs

/-- Whether the normalized bytes are a proper prefix of at least one keyword. -/
def hasProperExtension (support : Support) (bs : Bytes) : Bool :=
  support.keys.any fun key => bs.isPrefixOf key && key != bs

end Support

/-- Result of classifying a complete candidate byte string against a keyword
support.  `properPrefix` is not acceptance; `exactAndProperPrefix` is acceptance
plus a warning that longer keywords share the prefix. -/
inductive PrefixClass where
  | none
  | properPrefix
  | exact
  | exactAndProperPrefix
  deriving DecidableEq, Repr

/-- Classification including normalization failure. -/
inductive Classified where
  /-- Normalization failed, for example non-ASCII bytes under ASCII-insensitive
  mode. -/
  | invalid
  | class (kind : PrefixClass)
  deriving DecidableEq, Repr

/-- A keyword declaration: normalized support plus the policy used to normalize
candidate tokens. -/
structure KeywordSet where
  policy : AsciiCase
  support : Support

namespace KeywordSet

/-- Build a set from an already-normalized support with exact, case-sensitive
raw-byte recognition. -/
def exact (support : Support) : KeywordSet :=
  ⟨.sensitive, support⟩

/-- Build a set from an ASCII-lowercase support with ASCII-insensitive raw-byte
recognition. -/
def asciiInsensitive (support : Support) : KeywordSet :=
  ⟨.insensitive, support⟩

/-- Exact membership for an already-normalized byte token. -/
def containsNormalizedBytes (keywords : KeywordSet) (bs : Bytes) : Bool :=
  keywords.support.contains bs

/-- Exact normalized-byte rank. -/
def rankNormalized? (keywords : KeywordSet) (bs : Bytes) : Option (Fin keywords.support.keys.length) :=
  keywords.support.rank? bs

/-- Exact raw-byte rank after policy normalization. -/
def rankBytes? (keywords : KeywordSet) (bs : Bytes) : Option (Fin keywords.support.keys.length) :=
  match normalizeBytes? keywords.policy bs with
  | some normalized => keywords.rankNormalized? normalized
  | none => none

/-- Exact byte-array rank after policy normalization. -/
def rankByteArray? (keywords : KeywordSet) (bs : ByteArray) : Option (Fin keywords.support.keys.length) :=
  keywords.rankBytes? bs.data.toList

/-- Exact string rank through the string's UTF-8 bytes. -/
def rankString? (keywords : KeywordSet) (s : String) : Option (Fin keywords.support.keys.length) :=
  keywords.rankBytes? (stringBytes s)

/-- Exact-token recognizer on raw bytes.  This never accepts by prefix. -/
def recognizesBytes (keywords : KeywordSet) (bs : Bytes) : Bool :=
  (keywords.rankBytes? bs).isSome

/-- Exact-token recognizer on a byte array. -/
def recognizesByteArray (keywords : KeywordSet) (bs : ByteArray) : Bool :=
  keywords.recognizesBytes bs.data.toList

/-- Exact-token recognizer on a Lean string, through its UTF-8 bytes. -/
def recognizesString (keywords : KeywordSet) (s : String) : Bool :=
  keywords.recognizesBytes (stringBytes s)

/-- String recognition is exactly byte recognition of the string's UTF-8 bytes. -/
theorem recognizesString_eq_bytes (keywords : KeywordSet) (s : String) :
    keywords.recognizesString s = keywords.recognizesBytes (stringBytes s) := rfl

/-- Byte-array recognition agrees with string recognition on the string's UTF-8
byte array. -/
theorem recognizesByteArray_toUTF8 (keywords : KeywordSet) (s : String) :
    keywords.recognizesByteArray s.toUTF8 = keywords.recognizesString s := rfl

/-- String rank is exactly byte rank of the string's UTF-8 bytes. -/
theorem rankString?_eq_bytes (keywords : KeywordSet) (s : String) :
    keywords.rankString? s = keywords.rankBytes? (stringBytes s) := rfl

/-- Raw-byte recognition succeeds exactly when normalization succeeds and the
normalized bytes are in the canonical support. -/
theorem recognizesBytes_iff {keywords : KeywordSet} {bs : Bytes} :
    keywords.recognizesBytes bs = true ↔
      ∃ normalized, normalizeBytes? keywords.policy bs = some normalized ∧
        normalized ∈ keywords.support.keys := by
  unfold recognizesBytes rankBytes?
  cases h : normalizeBytes? keywords.policy bs with
  | none => simp
  | some normalized =>
    simp [rankNormalized?, Support.rank?_isSome_eq_contains, Support.contains_iff]

/-- Exact and ASCII-insensitive sets over the same support agree on byte strings
whose ASCII-insensitive normalization succeeds to the original bytes. -/
theorem recognizesBytes_exact_eq_asciiInsensitive_of_normalized
    (support : Support) {bs : Bytes} (h : normalizeBytes? .insensitive bs = some bs) :
    (KeywordSet.exact support).recognizesBytes bs =
      (KeywordSet.asciiInsensitive support).recognizesBytes bs := by
  unfold KeywordSet.recognizesBytes KeywordSet.rankBytes? KeywordSet.exact KeywordSet.asciiInsensitive
  rw [show normalizeBytes? .sensitive bs = some bs from normalizeBytes?_sensitive bs, h]
  simp [KeywordSet.rankNormalized?]

/-- Classify an already-normalized byte string. -/
def classifyNormalizedBytes (keywords : KeywordSet) (bs : Bytes) : PrefixClass :=
  let exact := keywords.containsNormalizedBytes bs
  let longer := keywords.support.hasProperExtension bs
  match exact, longer with
  | false, false => .none
  | false, true => .properPrefix
  | true, false => .exact
  | true, true => .exactAndProperPrefix

/-- Classify raw bytes after policy normalization.  This is separate from
`recognizesBytes`: callers must opt in to prefix behavior. -/
def classifyBytes (keywords : KeywordSet) (bs : Bytes) : Classified :=
  match normalizeBytes? keywords.policy bs with
  | none => .invalid
  | some normalized => .class (keywords.classifyNormalizedBytes normalized)

/-- Classify a byte array after policy normalization. -/
def classifyByteArray (keywords : KeywordSet) (bs : ByteArray) : Classified :=
  keywords.classifyBytes bs.data.toList

/-- Classify a string through its UTF-8 bytes. -/
def classifyString (keywords : KeywordSet) (s : String) : Classified :=
  keywords.classifyBytes (stringBytes s)

/-- String classification is byte classification of the string's UTF-8 bytes. -/
theorem classifyString_eq_bytes (keywords : KeywordSet) (s : String) :
    keywords.classifyString s = keywords.classifyBytes (stringBytes s) := rfl

/-- Implementation-independent equality of keyword declarations. -/
def ExtEq (a b : KeywordSet) : Prop :=
  a.policy = b.policy ∧ ∀ bs, a.recognizesBytes bs = b.recognizesBytes bs

end KeywordSet

/-- A finite keyword map over the same normalized-domain machinery as
`KeywordSet`.  `values[i]` is the payload for canonical rank `i`; duplicate
payloads are allowed, but duplicate normalized keys are rejected by notation. -/
structure KeywordMap (α : Type u) where
  keywords : KeywordSet
  values : Array α
  aligned : values.size = keywords.support.keys.length

namespace KeywordMap

variable {α : Type u}

/-- Allocation-free set projection: the map carries its set domain directly. -/
def toSet (m : KeywordMap α) : KeywordSet :=
  m.keywords

/-- Rank over the projected keyword set. -/
def rankBytes? (m : KeywordMap α) (bs : Bytes) : Option (Fin m.keywords.support.keys.length) :=
  m.keywords.rankBytes? bs

/-- Exact domain recognition through the projected set. -/
def recognizesBytes (m : KeywordMap α) (bs : Bytes) : Bool :=
  m.toSet.recognizesBytes bs

/-- Exact lookup for an already-normalized byte token. -/
def lookupNormalizedBytes (m : KeywordMap α) (bs : Bytes) : Option α :=
  match m.keywords.support.rankNat? bs with
  | none => none
  | some n => m.values[n]?

/-- Exact lookup on raw bytes after policy normalization. -/
def lookupBytes (m : KeywordMap α) (bs : Bytes) : Option α :=
  match normalizeBytes? m.keywords.policy bs with
  | none => none
  | some normalized => m.lookupNormalizedBytes normalized

/-- Exact lookup on a byte array after policy normalization. -/
def lookupByteArray (m : KeywordMap α) (bs : ByteArray) : Option α :=
  m.lookupBytes bs.data.toList

/-- Exact lookup on a Lean string through its UTF-8 bytes. -/
def lookupString (m : KeywordMap α) (s : String) : Option α :=
  m.lookupBytes (stringBytes s)

/-- Map projection preserves exact raw-byte recognition. -/
theorem toSet_recognizesBytes (m : KeywordMap α) (bs : Bytes) :
    m.toSet.recognizesBytes bs = m.recognizesBytes bs := rfl

/-- Lookup domain for normalized bytes is exactly the projected set domain. -/
theorem lookupNormalizedBytes_isSome_eq_contains (m : KeywordMap α) (bs : Bytes) :
    (m.lookupNormalizedBytes bs).isSome = m.keywords.containsNormalizedBytes bs := by
  unfold lookupNormalizedBytes KeywordSet.containsNormalizedBytes Support.contains
  cases h : m.keywords.support.rankNat? bs with
  | none => simp
  | some n =>
    have hbound : n < m.keywords.support.keys.length := (m.keywords.support.rankSound bs n h).1
    have hvalue : n < m.values.size := by simpa [m.aligned] using hbound
    simp
    exact hvalue

/-- Lookup domain for raw bytes is exactly the projected set domain. -/
theorem lookupBytes_isSome_eq_recognizesBytes (m : KeywordMap α) (bs : Bytes) :
    (m.lookupBytes bs).isSome = m.recognizesBytes bs := by
  unfold lookupBytes recognizesBytes KeywordSet.recognizesBytes KeywordSet.rankBytes?
  cases h : normalizeBytes? m.keywords.policy bs with
  | none => simp [h, toSet]
  | some normalized =>
    simp [h, toSet, lookupNormalizedBytes_isSome_eq_contains, KeywordSet.containsNormalizedBytes,
      KeywordSet.rankNormalized?, Support.rank?_isSome_eq_contains]

/-- String lookup is exactly byte lookup of the string's UTF-8 bytes. -/
theorem lookupString_eq_bytes (m : KeywordMap α) (s : String) :
    m.lookupString s = m.lookupBytes (stringBytes s) := rfl

end KeywordMap

end Silmaril.Data.Keyword
