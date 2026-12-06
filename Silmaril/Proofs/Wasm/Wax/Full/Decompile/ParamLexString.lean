module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LexString

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param.LexString
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.PR
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

/-! These lemmas expose the production lexer at the renderer's escaped-byte boundary.
They leave both the source suffix and the starting scalar cursor arbitrary. -/

theorem hexDigit_facts : ∀ n, n < 16 →
    Lex.isHexDigit (Escape.hexDigit n) = true ∧ Lex.hexVal (Escape.hexDigit n) = n := by
  decide

theorem string_hexByte {src : LexSource} {pre tail : List Char} {b : UInt8}
    {acc : Array UInt8}
    (h : src.chars.toList = pre ++ Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte b ++ tail) :
    Lex.string src pre.length acc = Lex.string src (pre.length + 4) (acc.push b) := by
  have hlt : pre.length < src.chars.size := by
    have hh := congrArg List.length h
    simp [Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte] at hh
    omega
  have h0 : src.chars[pre.length]? = some '\\' := by
    rw [getElem?_arr, h]
    simp [Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte, List.append_assoc]
  have h1 : src.chars[pre.length + 1]? = some 'x' := by
    rw [getElem?_arr, h]
    simp [Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte, List.append_assoc]
  have h2 : src.chars[pre.length + 2]? = some (Escape.hexDigit (b.toNat / 16)) := by
    rw [getElem?_arr, h]
    simp [Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte, List.append_assoc]
  have h3 : src.chars[pre.length + 3]? = some (Escape.hexDigit (b.toNat % 16)) := by
    rw [getElem?_arr, h]
    simp [Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte, List.append_assoc]
  have hd1 := hexDigit_facts (b.toNat / 16) (by have := b.toNat_lt; omega)
  have hd2 := hexDigit_facts (b.toNat % 16) (Nat.mod_lt _ (by decide))
  have hc : src.chars[pre.length] = '\\' := by simpa [hlt] using h0
  rw [Lex.string]
  rw [dite_eq_left hlt]
  simp only [hc, Lex.isStringChar, Bool.and_self, h1, h2, h3, hd1.1, hd2.1,
    ↓reduceIte, hd1.2, hd2.2]
  simp only [show ('\\' == '"') = false by decide,
    show ('\\' == '\\') = true by decide]
  simp [Lex.isControl]
  have hx : UInt8.ofNat (b.toNat / 16) * 16 + UInt8.ofNat (b.toNat % 16) = b := by
    cases b with
    | ofBitVec v =>
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_add, BitVec.toNat_mul]
      have hv := v.isLt
      omega
  rw [hx]

theorem string_hexBody {src : LexSource} {pre suffix : List Char} {bytes : List UInt8}
    {acc : Array UInt8}
    (h : src.chars.toList = pre ++ hexBody bytes ++ '"' :: suffix) :
    Lex.string src pre.length acc =
      .ok (acc ++ bytes.toArray, pre.length + (hexBody bytes).length + 1) := by
  induction bytes generalizing pre acc with
  | nil =>
    have hs := string_scan (src := src) [] pre suffix acc (by simpa [hexBody] using h) (by simp)
    simpa [hexBody, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  | cons b bs ih =>
    have hs := string_hexByte (src := src) (pre := pre) (tail := hexBody bs ++ '"' :: suffix)
      (b := b) (acc := acc) (by simpa [hexBody, List.append_assoc] using h)
    have hi := ih (pre := pre ++ Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte b)
      (acc := acc.push b) (by simpa [hexBody, List.append_assoc] using h)
    rw [hs]
    have hlenByte : (Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte b).length = 4 := by
      simp [Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte]
    have hlen : (hexBody (b :: bs)).length = 4 + (hexBody bs).length := by
      simp only [hexBody, List.flatMap_cons, List.length_append, hlenByte]
    have hpre : (pre ++ Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.hexByte b).length =
        pre.length + 4 := by
      simp [List.length_append, hlenByte]
    rw [hpre] at hi
    rw [hlen, List.toArray_cons, Array.push_eq_append]
    simpa [Array.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

theorem step_quoted {src : LexSource} {pre body suffix : List Char} {bytes : List UInt8}
    (h : src.chars.toList = pre ++ quoted body suffix)
    (hall : body.all Lex.isStringChar = true)
    (hbytes : body.flatMap Lex.utf8Bytes = bytes) :
    Lex.step src pre.length =
      .ok (some ⟨.string bytes, src.loc pre.length (pre.length + body.length + 2)⟩,
        pre.length + body.length + 2) := by
  have h' : src.chars.toList = pre ++ ['"'] ++ body ++ '"' :: suffix := by
    simpa [quoted] using h
  cases body with
  | nil =>
    cases hbytes
    have hb := best_string (pre := pre) (post := suffix) (c1 := '"') (by simpa using h')
    have hs := string_scan (src := src) [] (pre ++ ['"']) suffix #[]
      (by simpa using h') (by simp)
    have hs' : Lex.string src (pre.length + 1) #[] = .ok (#[], pre.length + 2) := by
      simpa [List.length_append] using hs
    simp only [Lex.step, hb, hs', bind, Except.bind]
    simp
  | cons d ds =>
    have hb := step_string (src := src) (pre := pre) (post := suffix) (d := d) (ds := ds) h'
      (by simpa using hall)
    simpa [hbytes, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LexString
