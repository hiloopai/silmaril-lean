module

public import Silmaril.Data.BytesTrie.Thms

/-!
# Keyword declarations

A `KeywordSet` separates the public support of a finite keyword declaration from
its lookup implementation.  The support is one canonical, sorted, duplicate-free
list of normalized byte strings; the fast backend is a `BytesMap Unit` derived
from that list, not a second editable table.

Case-insensitive declarations use ASCII-only folding: `A`-`Z` become `a`-`z` and
any byte outside ASCII makes recognition invalid.  There is intentionally no
Unicode case folding.  Exact-token recognition consumes the whole byte string;
prefix classification is a separate API so callers cannot accept by prefix by
accident.
-/

@[expose] public section

namespace Silmaril.Data.Keyword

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

/-- A canonical byte support as a sorted, duplicate-free list plus a derived
byte-trie backend.  Equality of this structure is representation equality; use
`ExtEq` to compare accepted tokens extensionally. -/
structure Support where
  keys : List Bytes
  sorted : keys.Pairwise (fun a b => byteLexLt a b = true)
  nodup : keys.Nodup
  backend : Silmaril.Data.BytesMap Unit
  exact : ∀ bs, backend.find? bs = if bs ∈ keys then some () else none

namespace Support

/-- Build the fast backend from the canonical support list. -/
def backendOfKeys (keys : List Bytes) : Silmaril.Data.BytesMap Unit :=
  ⟨(Silmaril.Data.BytesTrie.empty.alterAll keys fun _ => some ()),
    Silmaril.Data.BytesTrie.canon_alterAll Silmaril.Data.BytesTrie.canon_empty keys
      (fun _ => some ())⟩

/-- The backend produced from `keys` recognizes exactly those keys. -/
theorem backendOfKeys_exact (keys : List Bytes) (bs : Bytes) :
    (backendOfKeys keys).find? bs = if bs ∈ keys then some () else none := by
  simpa [backendOfKeys, Silmaril.Data.BytesMap.find?, Silmaril.Data.BytesTrie.find?_empty] using
    Silmaril.Data.BytesTrie.find?_alterAll Silmaril.Data.BytesTrie.canon_empty.wf keys
      (fun _ => some ()) bs

/-- Constructor used by declarations and the macro: proofs certify the support;
the backend is derived. -/
def ofKeys (keys : List Bytes)
    (sorted : keys.Pairwise (fun a b => byteLexLt a b = true))
    (nodup : keys.Nodup) : Support where
  keys := keys
  sorted := sorted
  nodup := nodup
  backend := backendOfKeys keys
  exact := backendOfKeys_exact keys

/-- Exact normalized-byte membership. -/
def contains (support : Support) (bs : Bytes) : Bool :=
  (support.backend.find? bs).isSome

/-- Support membership is exact in the canonical key list. -/
theorem contains_iff {support : Support} {bs : Bytes} :
    support.contains bs = true ↔ bs ∈ support.keys := by
  rw [contains, support.exact]
  by_cases h : bs ∈ support.keys <;> simp [h]

/-- Implementation-independent equality of supports. -/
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

/-- Exact membership for an already-normalized byte token. -/
def containsNormalizedBytes (keywords : KeywordSet) (bs : Bytes) : Bool :=
  keywords.support.contains bs

/-- Exact-token recognizer on raw bytes.  This never accepts by prefix. -/
def recognizesBytes (keywords : KeywordSet) (bs : Bytes) : Bool :=
  match normalizeBytes? keywords.policy bs with
  | some normalized => keywords.containsNormalizedBytes normalized
  | none => false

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

/-- Raw-byte recognition succeeds exactly when normalization succeeds and the
normalized bytes are in the canonical support. -/
theorem recognizesBytes_iff {keywords : KeywordSet} {bs : Bytes} :
    keywords.recognizesBytes bs = true ↔
      ∃ normalized, normalizeBytes? keywords.policy bs = some normalized ∧
        normalized ∈ keywords.support.keys := by
  unfold recognizesBytes containsNormalizedBytes
  cases normalizeBytes? keywords.policy bs <;> simp [Support.contains_iff]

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

end Silmaril.Data.Keyword
