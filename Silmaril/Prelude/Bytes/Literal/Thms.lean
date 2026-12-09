module

public import Silmaril.Prelude.Bytes.Literal.Defs
public import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Prelude.Bytes.Literal

/-! # Checked byte-literal frontend and `OfBytes` theorems

Header of laws for `Silmaril.ByteLiteral` and `Silmaril.KBytes.ofList`:

* `KBytes.ofList` always produces a well-formed canonical tree holding the exact byte list,
  yielding `OfBytes KBytes` and `OfBytes {t : KBytes // t.wf = true}`.
* `parseChars` / `parseBody` / `parseRawLit` enforce the single-escape-layer grammar
  (`\"`, `\\`, exact two-digit `\xHH`), encode plain ASCII as single bytes and raw non-ASCII
  Unicode as UTF-8 (`parseBody_plain_utf8`, `parseBody_plain_ascii`), compose across
  concatenation (`parseChars_append`), reject unsupported/malformed escapes, and reach every
  finite byte list (`parseBody_renderHex`, `parseRawLit_renderHex`).
* `OfBytes` implies `BytesLike.Surjective`; non-surjective partial types have no `OfBytes`
  instance (`OfBytes.not_ofBytes_of_not_surjective`).

Proofs longer than a few lines live in `Silmaril.Proofs.Prelude.Bytes.Literal`.
-/

@[expose] public section

namespace Silmaril

namespace KBytes

/-- `KBytes.ofList` is always well-formed. -/
theorem wf_ofList (bs : List UInt8) : (ofList bs).wf = true :=
  Proofs.Prelude.Bytes.Literal.wf_ofList bs

/-- `KBytes.ofList` holds the exact byte list `bs`. -/
@[simp] theorem toList_ofList (bs : List UInt8) : (ofList bs).toList = bs :=
  Proofs.Prelude.Bytes.Literal.toList_ofList bs

/-- The cached length of `KBytes.ofList bs` equals `bs.length`. -/
@[simp] theorem len_ofList (bs : List UInt8) : (ofList bs).len = bs.length :=
  Proofs.Prelude.Bytes.Literal.len_ofList bs

/-- Converting `KBytes.ofList bs` to `ByteArray` yields `ByteArray.mk ⟨bs⟩`. -/
@[simp] theorem toByteArray_ofList (bs : List UInt8) :
    (ofList bs).toByteArray = ByteArray.mk ⟨bs⟩ :=
  Proofs.Prelude.Bytes.Literal.toByteArray_ofList bs

/-- Empty byte list builds `KBytes.empty`. -/
@[simp] theorem ofList_nil : ofList [] = empty := rfl

/-- Any nonempty byte list of at most 4 KiB packs into one leaf. -/
theorem ofList_le_defaultChunkSize {bs : List UInt8} (hne : bs ≠ [])
    (hle : bs.length ≤ defaultChunkSize) :
    ofList bs = leaf bs.length (leVal bs) :=
  Proofs.Prelude.Bytes.Literal.ofList_le_defaultChunkSize hne hle

end KBytes

namespace ByteLiteral

/-- Raw `KBytes` is partial as a `BytesLike` (malformed trees have no spelling), but every
byte list constructs a well-formed canonical tree via `KBytes.ofList`. -/
instance : OfBytes KBytes where
  ofBytes := KBytes.ofList
  sound bs := ⟨KBytes.wf_ofList bs, KBytes.toList_ofList bs⟩

/-- Well-formed `KBytes` subtype receives the same canonical tree with its `wf` witness. -/
instance : OfBytes {t : KBytes // t.wf = true} where
  ofBytes bs := ⟨KBytes.ofList bs, KBytes.wf_ofList bs⟩
  sound bs := KBytes.toList_ofList bs

/-! ## Hex helpers and outer quotes -/

theorem hexNibble?_hexDigitUpper (n : Nat) (hn : n < 16) :
    hexNibble? (hexDigitUpper n) = some n :=
  Proofs.Prelude.Bytes.Literal.hexNibble?_hexDigitUpper n hn

theorem hexNibble?_lt {c : Char} {n : Nat} (h : hexNibble? c = some n) : n < 16 :=
  Proofs.Prelude.Bytes.Literal.hexNibble?_lt h

@[simp] theorem stripOuterQuotes?_quote (cs : List Char) :
    stripOuterQuotes? ('"' :: (cs ++ ['"'])) = some cs :=
  Proofs.Prelude.Bytes.Literal.stripOuterQuotes?_quote cs

/-! ## Checked frontend laws -/

@[simp] theorem parseBody_empty : parseBody "" = .ok [] := rfl

@[simp] theorem parseRawLit_empty : parseRawLit "\"\"" = .ok [] := rfl

theorem parseChars_pos_irrel {cs : List Char} {p q : Nat} {bs : List UInt8}
    (h : parseChars p cs = .ok bs) : parseChars q cs = .ok bs :=
  Proofs.Prelude.Bytes.Literal.parseChars_pos_irrel h

theorem parseChars_plain_char {p : Nat} {c : Char} (hq : c ≠ '"') (hb : c ≠ '\\')
    (rest : List Char) :
    parseChars p (c :: rest) = (String.utf8EncodeChar c ++ ·) <$> parseChars (p + 1) rest :=
  Proofs.Prelude.Bytes.Literal.parseChars_plain_char hq hb rest

theorem parseChars_quote (p : Nat) (rest : List Char) :
    parseChars p ('\\' :: '"' :: rest) = ((0x22 : UInt8) :: ·) <$> parseChars (p + 2) rest := by
  simp only [parseChars]; cases parseChars (p + 2) rest <;> rfl

theorem parseChars_backslash (p : Nat) (rest : List Char) :
    parseChars p ('\\' :: '\\' :: rest) = ((0x5C : UInt8) :: ·) <$> parseChars (p + 2) rest := by
  simp only [parseChars]; cases parseChars (p + 2) rest <;> rfl

theorem parseChars_hex {p : Nat} {h1 h2 : Char} {hi lo : Nat}
    (hh1 : hexNibble? h1 = some hi) (hh2 : hexNibble? h2 = some lo) (rest : List Char) :
    parseChars p ('\\' :: 'x' :: h1 :: h2 :: rest) =
      (UInt8.ofNat (hi * 16 + lo) :: ·) <$> parseChars (p + 4) rest := by
  simp only [parseChars, hh1, hh2]; cases parseChars (p + 4) rest <;> rfl

theorem parseChars_unescapedQuote (p : Nat) (rest : List Char) :
    parseChars p ('"' :: rest) = .error (.unescapedQuote p) := rfl

theorem parseChars_danglingBackslash (p : Nat) :
    parseChars p ['\\'] = .error (.danglingBackslash p) := rfl

theorem parseChars_incompleteHexEscape_nil (p : Nat) :
    parseChars p ['\\', 'x'] = .error (.incompleteHexEscape p) := rfl

theorem parseChars_incompleteHexEscape_one (p : Nat) (c : Char) :
    parseChars p ['\\', 'x', c] = .error (.incompleteHexEscape p) := rfl

theorem parseChars_unsupported {p : Nat} {c : Char}
    (hq : c ≠ '"') (hb : c ≠ '\\') (hx : c ≠ 'x') (rest : List Char) :
    parseChars p ('\\' :: c :: rest) = .error (.unsupportedEscape p c) :=
  Proofs.Prelude.Bytes.Literal.parseChars_unsupported hq hb hx rest

/-- Plain text without `"` or `\` encodes to its exact UTF-8 byte sequence (covering both
ASCII and raw non-ASCII Unicode scalar values). -/
theorem parseBody_plain_utf8 {s : String} (h : ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\') :
    parseBody s = .ok s.toUTF8.data.toList :=
  Proofs.Prelude.Bytes.Literal.parseBody_plain_utf8 h

/-- Plain ASCII text without `"` or `\` encodes to its exact single-byte ASCII octets. -/
theorem parseBody_plain_ascii {s : String}
    (h : ∀ c ∈ s.toList, c.toNat < 128 ∧ c ≠ '"' ∧ c ≠ '\\') :
    parseBody s = .ok (s.toList.map fun c => c.val.toUInt8) :=
  Proofs.Prelude.Bytes.Literal.parseBody_plain_ascii h

/-- Compositionality: concatenating two valid byte-literal bodies concatenates their bytes. -/
theorem parseChars_append {cs₁ cs₂ : List Char} {p q : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : parseChars p cs₁ = .ok bs₁) (h₂ : parseChars q cs₂ = .ok bs₂) :
    parseChars p (cs₁ ++ cs₂) = .ok (bs₁ ++ bs₂) :=
  Proofs.Prelude.Bytes.Literal.parseChars_append h₁ h₂

/-- Surjectivity: every finite byte sequence has a valid all-hex byte-literal body. -/
@[simp] theorem parseBody_renderHex (bs : List UInt8) :
    parseBody (renderHex bs) = .ok bs :=
  Proofs.Prelude.Bytes.Literal.parseBody_renderHex bs

/-- Surjectivity on quoted raw literals: every finite byte list is reached by `parseRawLit`. -/
@[simp] theorem parseRawLit_renderHex (bs : List UInt8) :
    parseRawLit ("\"" ++ renderHex bs ++ "\"") = .ok bs :=
  Proofs.Prelude.Bytes.Literal.parseRawLit_renderHex bs

/-! ## `OfBytes` laws -/

universe u

/-- Any `OfBytes` carrier is surjective onto `List UInt8`. -/
theorem OfBytes.surjective {α : Type u} [BytesLike α] [OfBytes α] :
    BytesLike.Surjective α :=
  ⟨fun bs => ⟨OfBytes.ofBytes bs, OfBytes.sound bs⟩⟩

/-- Non-surjective (partial-domain) `BytesLike` types admit no total `OfBytes` instance. -/
theorem OfBytes.not_ofBytes_of_not_surjective {α : Type u} [BytesLike α]
    (h : ¬ BytesLike.Surjective α) : OfBytes α → False :=
  fun inst => h (@OfBytes.surjective α _ inst)

/-- Round-trip through `BytesToList` for functional total carriers (`List UInt8`, `ByteArray`,
`{t : KBytes // t.wf = true}`). -/
theorem OfBytes.toByteList_ofBytes {α : Type u} [BytesLike α] [BytesLike.Functional α]
    [BytesLike.BytesToList α] [OfBytes α] (bs : List UInt8) :
    BytesLike.toByteList (OfBytes.ofBytes (α := α) bs) = bs :=
  Proofs.Prelude.Bytes.Literal.OfBytes.toByteList_ofBytes bs

/-- Round-trip through `PartialEncoder` (including raw `KBytes`). -/
theorem OfBytes.encode_ofBytes {α : Type u} [BytesLike α] [BytesLike.Functional α]
    [BytesLike.PartialEncoder α] [OfBytes α] (bs : List UInt8) :
    BytesLike.encode (OfBytes.ofBytes (α := α) bs) = some bs :=
  Proofs.Prelude.Bytes.Literal.OfBytes.encode_ofBytes bs

end ByteLiteral

end Silmaril
