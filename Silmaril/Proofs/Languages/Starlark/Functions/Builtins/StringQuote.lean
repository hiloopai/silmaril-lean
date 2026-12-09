module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode.Thms
import Init.Data.String.Lemmas.Decode
import Init.Omega

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem printRanges_wellFormed : unicodePrintRanges.WellFormed 0 0x110000 := by decide

private theorem printable_iff (code : Nat) :
    unicodePrintRanges.contains code = true ↔ unicodePrintRanges.Covers code :=
  scalarRanges_contains_iff_covers printRanges_wellFormed code

private theorem scalar_eq {c : Char} {out : List UInt8} (ran : QuotesScalar c out) :
    quoteScalar c = out := by
  cases ran with
  | named escape => simp [quoteScalar, escape]
  | printable unnamed present => simp [quoteScalar, unnamed, (printable_iff _).mpr present]
  | control unnamed absent control =>
    simp only [quoteScalar, unnamed, ite_eq_right (fun h => absent ((printable_iff _).mp h)),
      ite_eq_left control]
  | bmp unnamed absent lower notDelete upper =>
    have notControl : ¬ (c.toNat < 32 ∨ c.toNat = 127) := by omega
    simp only [quoteScalar, unnamed, ite_eq_right (fun h => absent ((printable_iff _).mp h)),
      ite_eq_right notControl, ite_eq_left upper]
  | supplementary unnamed absent lower =>
    have notControl : ¬ (c.toNat < 32 ∨ c.toNat = 127) := by omega
    simp only [quoteScalar, unnamed, ite_eq_right (fun h => absent ((printable_iff _).mp h)),
      ite_eq_right notControl, ite_eq_right (Nat.not_lt.mpr lower)]

private theorem scalar_total (c : Char) : ∃ out, QuotesScalar c out := by
  cases named : quoteNamedEscape c.toNat with
  | some => exact ⟨_, .named named⟩
  | none =>
    cases printable : unicodePrintRanges.contains c.toNat
    · have absent : ¬ unicodePrintRanges.Covers c.toNat := by simp [← printable_iff, printable]
      by_cases control : c.toNat < 32 ∨ c.toNat = 127
      · exact ⟨_, .control named absent control⟩
      · by_cases bmp : c.toNat < 65536
        · exact ⟨_, .bmp named absent (by omega) (by omega) bmp⟩
        · exact ⟨_, .supplementary named absent (by omega)⟩
    · exact ⟨_, .printable named ((printable_iff _).mp printable)⟩

private theorem decode_iff (source : ByteArray) (offset : Nat) (c : Char) :
    source.utf8DecodeChar? offset = some c ↔
      ∃ tail, source.extract offset source.size = (String.utf8EncodeChar c).toByteArray ++ tail := by
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract]
  exact ⟨ByteArray.exists_of_utf8DecodeChar?_eq_some,
    fun ⟨_, encoded⟩ => encoded ▸ ByteArray.utf8DecodeChar?_utf8EncodeChar_append⟩

private theorem quoteFold_eq {source : ByteArray} {offset : Nat} {out : List UInt8}
    (ran : QuoteBodies source offset out) {α : Type}
    (emit finish : α → List UInt8 → α)
    (empty : ∀ (acc : α), finish acc [] = acc)
    (cons : ∀ (acc : α) chunk rest, finish (emit acc chunk) rest = finish acc (chunk ++ rest))
    (acc : α) : quoteFold source emit offset acc = finish acc out := by
  induction ran generalizing acc with
  | done past =>
    rw [quoteFold, dite_eq_right (Nat.not_lt.mpr past), empty]
  | @scalar offset c piece rest tail encoded rendered _ ih =>
    have decode := (decode_iff source offset c).mpr ⟨tail, encoded⟩
    have fits := ByteArray.le_size_of_utf8DecodeChar?_eq_some decode
    have reached : offset < source.size := by have := c.utf8Size_pos; omega
    rw [quoteFold, dite_eq_left reached, decode]
    change quoteFold source emit (offset + c.utf8Size) (emit acc (quoteScalar c)) = _
    rw [scalar_eq rendered, ih, cons]
  | @malformed offset rest reached invalid _ ih =>
    have decode : source.utf8DecodeChar? offset = none := by
      cases read : source.utf8DecodeChar? offset with
      | none => rfl
      | some c =>
        obtain ⟨tail, encoded⟩ := (decode_iff source offset c).mp read
        exact (invalid c tail encoded).elim
    rw [quoteFold, dite_eq_left reached, decode, ih, cons]

private theorem bodies_total (source : ByteArray) (offset : Nat) : ∃ out, QuoteBodies source offset out := by
  by_cases reached : offset < source.size
  · cases decode : source.utf8DecodeChar? offset with
    | some c =>
      have positive := c.utf8Size_pos
      obtain ⟨_, rendered⟩ := scalar_total c
      obtain ⟨_, body⟩ := bodies_total source (offset + c.utf8Size)
      obtain ⟨_, encoded⟩ := (decode_iff source offset c).mp decode
      exact ⟨_, .scalar encoded rendered body⟩
    | none =>
      obtain ⟨_, body⟩ := bodies_total source (offset + 1)
      exact ⟨_, .malformed reached (fun c tail encoded =>
        Option.some_ne_none c (((decode_iff source offset c).mpr ⟨tail, encoded⟩).symm.trans decode)) body⟩
  · exact ⟨[], .done (Nat.le_of_not_gt reached)⟩
termination_by source.size - offset
decreasing_by all_goals omega

private theorem size_eq {source : ByteArray} {out : List UInt8} (ran : QuotedStringBytes source out) :
    quoteStringSize source = out.length := by
  unfold QuotedStringBytes at ran
  rcases ran with ⟨body, scan, rfl⟩
  unfold quoteStringSize
  rw [quoteFold_eq scan _ (fun n bytes => n + bytes.length)]
  · simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · intro n; simp
  · intro n chunk rest; simp [Nat.add_assoc]

private theorem bytes_eq {source : ByteArray} {out : List UInt8} (ran : QuotedStringBytes source out) :
    quoteStringBytes source = out := by
  unfold QuotedStringBytes at ran
  rcases ran with ⟨body, scan, rfl⟩
  unfold quoteStringBytes
  rw [quoteFold_eq scan _ (fun acc bytes => bytes.reverse ++ acc)]
  · simp
  · intro acc; simp
  · intro acc chunk rest; simp [List.reverse_append, List.append_assoc]

private theorem bytes_total (source : ByteArray) : ∃ out, QuotedStringBytes source out := by
  obtain ⟨body, scan⟩ := bodies_total source 0
  refine ⟨34 :: body ++ [34], ?_⟩
  unfold QuotedStringBytes
  exact ⟨body, scan, rfl⟩

theorem quotedStringBytes_iff (source : ByteArray) (bytes : List UInt8) :
    QuotedStringBytes source bytes ↔ quoteStringBytes source = bytes := by
  constructor
  · exact bytes_eq
  · intro rendered
    obtain ⟨out, ran⟩ := bytes_total source
    exact ((bytes_eq ran).symm.trans rendered) ▸ ran

theorem quoteStringSize_eq_length (source : ByteArray) :
    quoteStringSize source = (quoteStringBytes source).length :=
  size_eq ((quotedStringBytes_iff ..).mpr rfl)

private theorem quote_eq {source : ByteArray} {out : Except Error (Array UInt8)} (ran : QuotesString source out) :
    quoteString source = out := by
  cases ran with
  | rendered bytes fits => simp [quoteString, size_eq bytes, bytes_eq bytes, checkSequenceSize, fits, bind, Except.bind, pure, Except.pure]
  | oversized bytes tooLarge =>
    simp [quoteString, size_eq bytes, checkSequenceSize, Nat.not_le.mpr tooLarge, bind, Except.bind]

theorem quotesString_iff (source : ByteArray) (out : Except Error (Array UInt8)) :
    QuotesString source out ↔ quoteString source = out := by
  constructor
  · exact quote_eq
  · intro checked
    obtain ⟨bytes, ran⟩ := bytes_total source
    by_cases fits : bytes.length ≤ sequenceSizeLimit
    · exact ((quote_eq (.rendered ran fits)).symm.trans checked) ▸ QuotesString.rendered ran fits
    · have large := Nat.lt_of_not_ge fits
      exact ((quote_eq (.oversized ran large)).symm.trans checked) ▸ QuotesString.oversized ran large

private theorem ascii_valid (bytes : List UInt8) (ascii : ∀ byte ∈ bytes, byte.toNat < 128) :
    bytes.toByteArray.IsValidUTF8 := by
  induction bytes with
  | nil => exact ByteArray.isValidUTF8_empty
  | cons byte rest ih =>
    have bound := ascii byte (List.mem_cons_self ..)
    have width : (Char.ofUInt8 byte).utf8Size = 1 := by
      rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
      change byte.toUInt32.toNat ≤ 127
      simpa using Nat.le_pred_of_lt bound
    have encoded : String.utf8EncodeChar (Char.ofUInt8 byte) = [byte] := by
      rw [String.utf8EncodeChar_eq_singleton width]
      simp [Char.ofUInt8]
    have head := encoded ▸ Char.isValidUTF8_toByteArray_utf8EncodeChar (c := Char.ofUInt8 byte)
    rw [← List.singleton_append, List.toByteArray_append]
    exact head.append (ih (fun next mem => ascii next (List.mem_cons_of_mem byte mem)))

private theorem hex_valid (tag : UInt8) (ascii : tag.toNat < 128) (width code : Nat) :
    (quoteHex tag width code).toByteArray.IsValidUTF8 := by
  apply ascii_valid
  intro byte mem
  simp only [quoteHex, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | ⟨digit, _, rfl⟩
  · decide
  · exact ascii
  · have nibble := Nat.mod_lt (code / 16 ^ (width - 1 - digit)) (by decide : 0 < 16)
    simp only [UInt8.toNat_ofNat']
    split <;> omega

private theorem scalar_valid {c : Char} {out : List UInt8} (ran : QuotesScalar c out) :
    out.toByteArray.IsValidUTF8 := by
  cases ran with
  | named escape =>
    apply ascii_valid
    intro byte mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · decide
    · unfold quoteNamedEscape at escape
      split at escape <;> cases escape <;> decide
  | printable => exact Char.isValidUTF8_toByteArray_utf8EncodeChar
  | control => exact hex_valid 120 (by decide) 2 c.toNat
  | bmp => exact hex_valid 117 (by decide) 4 c.toNat
  | supplementary => exact hex_valid 85 (by decide) 8 c.toNat

private theorem body_valid {source : ByteArray} {offset : Nat} {body : List UInt8}
    (ran : QuoteBodies source offset body) : body.toByteArray.IsValidUTF8 := by
  induction ran with
  | done => exact ByteArray.isValidUTF8_empty
  | scalar _ quoted _ ih => rw [List.toByteArray_append]; exact (scalar_valid quoted).append ih
  | malformed _ _ _ ih => rw [List.toByteArray_append]; exact (hex_valid 120 (by decide) ..).append ih

theorem quoteString_validUTF8 {source : ByteArray} {bytes : Array UInt8}
    (checked : quoteString source = .ok bytes) : (ByteArray.mk bytes).IsValidUTF8 := by
  cases (quotesString_iff ..).mpr checked with
  | rendered rendered _ =>
    unfold QuotedStringBytes at rendered
    rcases rendered with ⟨body, scanned, rfl⟩
    have valid : (([34] ++ body) ++ [34]).toByteArray.IsValidUTF8 := by
      rw [List.toByteArray_append, List.toByteArray_append]
      exact ((by decide : ([34] : List UInt8).toByteArray.IsValidUTF8).append (body_valid scanned)).append
        (by decide)
    exact (ByteArray.ext List.data_toByteArray) ▸ valid

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
