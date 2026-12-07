module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Defs

@[expose] public section

/-! # The production `lex` of the immutable `i32` constant-global template

`gConstText b` is `gPreText ++ literal ++ gSufText`, ASCII. As in `ConstLex` (whose
`decode_off`, `run_*` steps, `bytes_run`, `noLonger_digit`, `identShort_minus` and
`digit_ascii` are reused), decoding gives scalar offsets equal to indices. The token stream is
the chain of production `Lex.step`s:
* `cfixed`, `cident`, `cspaces`, `cnewline`, `cstring`: the `LexInt.Steps` lemmas, restated
  for a concrete chunk `C` at **any** offset `A.length`. The fixed prefix is the case `A = []`.
  The suffix is the case `A = gPreText ++ literal`, whose length depends on the literal;
* `run_gprefix`: 24 steps from 0 to the literal at 41, with the 14 prefix tokens;
* the literal: an optional `-` (`gstep_minus`), then `INT` (`LexInt.step_int`, stop `;`);
* `run_gsuffix`: 32 steps and end of input, from the `;` after the literal;
* `gTail_false`, `gTail_true`, `final_false`, `final_true`: the shared `gTailToks` of
  `GlobalConstSource` (#8925), with its `constPrefixToks.drop 9` shift, is exactly the run's
  array once locations are offsets.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstLex

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Wasm.Wax.Full.Decompile.Param
open DU

/-! ## Steps inside a concrete chunk `C`, at any offset `A.length` -/

theorem csplit (A C X : List Char) (i : Nat) (w : List Char) (c : Char)
    (hC : C.drop i = w ++ c :: C.drop (i + w.length + 1)) :
    A ++ C ++ X = (A ++ C.take i) ++ w ++ c :: (C.drop (i + w.length + 1) ++ X) := by
  conv_lhs => rw [← List.take_append_drop i C, hC]
  simp

section Chunk

variable {src : LexSource} {A C X : List Char} (hX : src.chars.toList = A ++ C ++ X)
include hX

theorem cfixed (i j : Nat) {s : String} {t : Token} {c0 c : Char} {rest : List Char}
    (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (hC : C.drop i = (c0 :: rest) ++ c :: C.drop (i + (c0 :: rest).length + 1))
    (hi : i ≤ C.length) (hj : i + (c0 :: rest).length = j) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) :
    Lex.step src (A.length + i) =
      .ok (some ⟨t, src.loc (A.length + i) (A.length + j)⟩, A.length + j) := by
  have := step_fixed (src := src) hs hmem (by rw [hX]; exact csplit A C X i _ c hC) hp hbs hl hid
  rwa [List.length_append, List.length_take_of_le hi, Nat.add_assoc, hj] at this

theorem cident (i j : Nat) (x : String) {c0 c : Char} {rest : List Char}
    (hx : x.toList = c0 :: rest)
    (hC : C.drop i = (c0 :: rest) ++ c :: C.drop (i + (c0 :: rest).length + 1))
    (hi : i ≤ C.length) (hj : i + (c0 :: rest).length = j) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false)
    (hascii : (c0 :: rest).all (·.toNat < 128) = true)
    (hns : x ∉ fixedTokens.map (·.1))
    (hl : NoLonger (c0 :: rest) c = true) :
    Lex.step src (A.length + i) =
      .ok (some ⟨.ident x, src.loc (A.length + i) (A.length + j)⟩, A.length + j) := by
  have hxs : String.ofList (c0 :: rest) = x := by rw [← hx, String.ofList_toList]
  have := step_ident' (src := src) (by rw [hX]; exact csplit A C X i _ c hC) hp hbs hs hr hc
    hascii (by rw [hxs]; exact hns) hl
  rwa [List.length_append, List.length_take_of_le hi, hxs, Nat.add_assoc, hj] at this

theorem cspaces (i n j : Nat) (hn : 0 < n) {c : Char}
    (hC : C.drop i = List.replicate n ' ' ++ c :: C.drop (i + n + 1))
    (hi : i ≤ C.length) (hj : i + n = j) (hc1 : c ≠ ' ') (hc2 : c ≠ '\t') :
    Lex.step src (A.length + i) = .ok (none, A.length + j) := by
  have := step_spaces (src := src) (n := n) (pre := A ++ C.take i)
    (post := C.drop (i + n + 1) ++ X) hn
    (by
      rw [hX]
      have := csplit A C X i (List.replicate n ' ') c (by rw [List.length_replicate]; exact hC)
      rw [List.length_replicate] at this
      exact this) hc1 hc2
  rwa [List.length_append, List.length_take_of_le hi, Nat.add_assoc, hj] at this

theorem cnewline (i j : Nat) (hC : C.drop i = '\n' :: C.drop (i + 1)) (hi : i ≤ C.length)
    (hj : i + 1 = j) : Lex.step src (A.length + i) = .ok (none, A.length + j) := by
  have h : src.chars.toList = (A ++ C.take i) ++ ['\n'] ++ (C.drop (i + 1) ++ X) := by
    rw [hX]
    conv_lhs => rw [← List.take_append_drop i C, hC]
    simp
  have := step_newline (src := src) h
  rwa [List.length_append, List.length_take_of_le hi, Nat.add_assoc, hj] at this

theorem cstring (i j : Nat) {d : Char} {ds : List Char} {bytes : List UInt8}
    (hC : C.drop i = ['"'] ++ (d :: ds) ++ '"' :: C.drop (i + (d :: ds).length + 2))
    (hi : i ≤ C.length) (hj : i + (d :: ds).length + 2 = j)
    (hall : (d :: ds).all isStringChar = true) (hbytes : (d :: ds).flatMap utf8Bytes = bytes) :
    Lex.step src (A.length + i) =
      .ok (some ⟨.string bytes, src.loc (A.length + i) (A.length + j)⟩, A.length + j) := by
  have hsplit : src.chars.toList = (A ++ C.take i) ++ ['"'] ++ (d :: ds) ++ '"' ::
      (C.drop (i + (d :: ds).length + 2) ++ X) := by
    rw [hX]
    conv_lhs => rw [← List.take_append_drop i C, hC]
    simp
  have := step_string (src := src) hsplit hall
  rw [List.length_append, List.length_take_of_le hi, hbytes] at this
  rwa [show A.length + i + (d :: ds).length + 2 = A.length + j by omega] at this

end Chunk

/-! ## The text -/

/-- The text before the literal: 41 ASCII scalars. -/
def gPreText : String := "type t_0 = fn() -> i32;\nconst g_0: i32 = "

/-- The text after the literal: 54 ASCII scalars. -/
def gSufText : String := ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n"

abbrev GP : List Char := gPreText.toList
abbrev GS : List Char := gSufText.toList

theorem GP_length : GP.length = 41 := by decide
theorem GS_length : GS.length = 54 := by decide

/-- The 14 prefix tokens with `src.loc` locations, in the order `Lex.run` pushes them. -/
def gPrefixArrAt (src : LexSource) : Array LToken :=
  #[⟨.type_, src.loc 0 4⟩, ⟨.ident "t_0", src.loc 5 8⟩, ⟨.equal, src.loc 9 10⟩,
    ⟨.fn, src.loc 11 13⟩, ⟨.lparen, src.loc 13 14⟩, ⟨.rparen, src.loc 14 15⟩,
    ⟨.arrow, src.loc 16 18⟩, ⟨.ident "i32", src.loc 19 22⟩, ⟨.semi, src.loc 22 23⟩,
    ⟨.const, src.loc 24 29⟩, ⟨.ident "g_0", src.loc 30 33⟩, ⟨.colon, src.loc 33 34⟩,
    ⟨.ident "i32", src.loc 35 38⟩, ⟨.equal, src.loc 39 40⟩]

/-- **The prefix:** 24 production steps from index 0 reach the literal at index 41. -/
theorem run_gprefix {src : LexSource} {x0 : Char} {X' : List Char}
    (hX0 : src.chars.toList = GP ++ x0 :: X') (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') (f : Nat) :
    Lex.run src (f + 24) 0 #[] = Lex.run src f 41 (gPrefixArrAt src) := by
  have hX : src.chars.toList = ([] : List Char) ++ GP ++ (x0 :: X') := by simpa using hX0
  show Lex.run src (f + 24) (([] : List Char).length + 0) #[] = _
  rw [run_tok (cfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't') (rest := ['y', 'p', 'e'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 4 1 5 (by decide) (c := 't') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 5 8 "t_0" (c0 := 't') (rest := ['_', '0']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 8 1 9 (by decide) (c := '=') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 9 10 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 10 1 11 (by decide) (c := 'f') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 11 13 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n'])
      (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 13 14 (s := "(") (t := .lparen) (c0 := '(') (rest := [])
      (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 14 15 (s := ")") (t := .rparen) (c0 := ')') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 15 1 16 (by decide) (c := '-') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 16 18 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 18 1 19 (by decide) (c := 'i') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 19 22 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ';')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 22 23 (s := ";") (t := .semi) (c0 := ';') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 23 24 (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 24 29 (s := "const") (t := .const) (c0 := 'c')
      (rest := ['o', 'n', 's', 't'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 29 1 30 (by decide) (c := 'g') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 30 33 "g_0" (c0 := 'g') (rest := ['_', '0']) (c := ':')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 33 34 (s := ":") (t := .colon) (c0 := ':') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 34 1 35 (by decide) (c := 'i') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 35 38 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 38 1 39 (by decide) (c := '=') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 39 40 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  have hlast : Lex.step src (([] : List Char).length + 40) = .ok (none, 41) := by
    have hsplit : src.chars.toList = GP.take 40 ++ List.replicate 1 ' ' ++ x0 :: X' := by
      rw [hX0]
      have : GP = GP.take 40 ++ List.replicate 1 ' ' := by decide
      conv_lhs => rw [this]
    have := step_spaces (src := src) (n := 1) (by decide) hsplit h1 h2
    rwa [List.length_take_of_le (by rw [GP_length]; decide)] at this
  rw [run_skip hlast]
  rfl

/-- The 19 suffix tokens and `eof`, pushed onto `acc`, with `src.loc` locations from `k`. -/
def gSufArrAt (src : LexSource) (k : Nat) (acc : Array LToken) : Array LToken :=
  let a := acc
  let a := a.push ⟨.semi, src.loc (k + 0) (k + 1)⟩
  let a := a.push ⟨.sharp, src.loc (k + 2) (k + 3)⟩
  let a := a.push ⟨.lbracket, src.loc (k + 3) (k + 4)⟩
  let a := a.push ⟨.ident "export", src.loc (k + 4) (k + 10)⟩
  let a := a.push ⟨.equal, src.loc (k + 11) (k + 12)⟩
  let a := a.push ⟨.string [114, 117, 110], src.loc (k + 13) (k + 18)⟩
  let a := a.push ⟨.rbracket, src.loc (k + 18) (k + 19)⟩
  let a := a.push ⟨.fn, src.loc (k + 20) (k + 22)⟩
  let a := a.push ⟨.ident "f_0", src.loc (k + 23) (k + 26)⟩
  let a := a.push ⟨.colon, src.loc (k + 26) (k + 27)⟩
  let a := a.push ⟨.ident "t_0", src.loc (k + 28) (k + 31)⟩
  let a := a.push ⟨.lparen, src.loc (k + 31) (k + 32)⟩
  let a := a.push ⟨.rparen, src.loc (k + 32) (k + 33)⟩
  let a := a.push ⟨.arrow, src.loc (k + 34) (k + 36)⟩
  let a := a.push ⟨.ident "i32", src.loc (k + 37) (k + 40)⟩
  let a := a.push ⟨.lbrace, src.loc (k + 41) (k + 42)⟩
  let a := a.push ⟨.ident "g_0", src.loc (k + 47) (k + 50)⟩
  let a := a.push ⟨.semi, src.loc (k + 50) (k + 51)⟩
  let a := a.push ⟨.rbrace, src.loc (k + 52) (k + 53)⟩
  let a := a.push ⟨.eof, src.loc (k + 54) (k + 54)⟩
  a

/-- **The suffix:** from the `;` after the literal, 32 production steps and end of input. -/
theorem run_gsuffix {src : LexSource} {A : List Char} (hX0 : src.chars.toList = A ++ GS)
    (f : Nat) (acc : Array LToken) :
    Lex.run src (f + 33) (A.length + 0) acc = .ok (gSufArrAt src A.length acc) := by
  have hX : src.chars.toList = A ++ GS ++ [] := by simpa using hX0
  rw [run_tok (cfixed hX 0 1 (s := ";") (t := .semi) (c0 := ';') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 1 2 (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 2 3 (s := "#") (t := .sharp) (c0 := '#') (rest := [])
      (c := '[') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 3 4 (s := "[") (t := .lbracket) (c0 := '[') (rest := [])
      (c := 'e') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cident hX 4 10 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 10 1 11 (by decide) (c := '=') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 11 12 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 12 1 13 (by decide) (c := '"') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cstring hX 13 18 (d := 'r') (ds := ['u', 'n']) (bytes := [114, 117, 110])
      (by decide) (by decide) (by decide) (by decide) bytes_run) (by simp)]
  rw [run_tok (cfixed hX 18 19 (s := "]") (t := .rbracket) (c0 := ']') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 19 20 (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 20 22 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 22 1 23 (by decide) (c := 'f') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 23 26 "f_0" (c0 := 'f') (rest := ['_', '0']) (c := ':')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 26 27 (s := ":") (t := .colon) (c0 := ':') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 27 1 28 (by decide) (c := 't') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 28 31 "t_0" (c0 := 't') (rest := ['_', '0']) (c := '(')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 31 32 (s := "(") (t := .lparen) (c0 := '(') (rest := [])
      (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 32 33 (s := ")") (t := .rparen) (c0 := ')') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 33 1 34 (by decide) (c := '-') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 34 36 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 36 1 37 (by decide) (c := 'i') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 37 40 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 40 1 41 (by decide) (c := '{') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 41 42 (s := "{") (t := .lbrace) (c0 := '{') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 42 43 (by decide) (by decide) (by decide))]
  rw [run_skip (cspaces hX 43 4 47 (by decide) (c := 'g') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 47 50 "g_0" (c0 := 'g') (rest := ['_', '0']) (c := ';')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 50 51 (s := ";") (t := .semi) (c0 := ';') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 51 52 (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 52 53 (s := "}") (t := .rbrace) (c0 := '}') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 53 54 (by decide) (by decide) (by decide))]
  have hsize : A.length + 54 = src.chars.size := by
    rw [← Array.length_toList, hX0, List.length_append, GS_length]
  rw [run_eof (step_eof' hsize) rfl]
  rfl

theorem GS_cons : GS = ';' :: GS.tail := by decide

theorem gstep_minus {src : LexSource} {d0 : Char} {X : List Char} (hd : isDigit d0 = true)
    (hX : src.chars.toList = GP ++ ['-'] ++ d0 :: X) :
    Lex.step src 41 = .ok (some ⟨.minus, src.loc 41 42⟩, 42) := by
  have hbs : d0 ≠ '\\' := by rintro rfl; exact absurd hd (by decide)
  have := step_fixed (src := src) (pre := GP) (post := X) (s := "-") (t := .minus) (c0 := '-')
    (rest := []) (c := d0) (by decide) (by decide) hX (by decide) (by simpa using hbs)
    (noLonger_digit hd) (identShort_minus d0)
  simpa [GP_length] using this

theorem gTail_false (s : String) :
    gTailToks false s =
      [tokAt (.int s) 41 (41 + s.length), tokAt .semi (41 + s.length) (41 + s.length + 1),
       tokAt .sharp (41 + s.length + 2) (41 + s.length + 3),
       tokAt .lbracket (41 + s.length + 3) (41 + s.length + 4),
       tokAt (.ident "export") (41 + s.length + 4) (41 + s.length + 10),
       tokAt .equal (41 + s.length + 11) (41 + s.length + 12),
       tokAt (.string [114, 117, 110]) (41 + s.length + 13) (41 + s.length + 18),
       tokAt .rbracket (41 + s.length + 18) (41 + s.length + 19),
       tokAt .fn (41 + s.length + 20) (41 + s.length + 22),
       tokAt (.ident "f_0") (41 + s.length + 23) (41 + s.length + 26),
       tokAt .colon (41 + s.length + 26) (41 + s.length + 27),
       tokAt (.ident "t_0") (41 + s.length + 28) (41 + s.length + 31),
       tokAt .lparen (41 + s.length + 31) (41 + s.length + 32),
       tokAt .rparen (41 + s.length + 32) (41 + s.length + 33),
       tokAt .arrow (41 + s.length + 34) (41 + s.length + 36),
       tokAt (.ident "i32") (41 + s.length + 37) (41 + s.length + 40),
       tokAt .lbrace (41 + s.length + 41) (41 + s.length + 42),
       tokAt (.ident "g_0") (41 + s.length + 47) (41 + s.length + 50),
       tokAt .semi (41 + s.length + 50) (41 + s.length + 51),
       tokAt .rbrace (41 + s.length + 52) (41 + s.length + 53),
       tokAt .eof (41 + s.length + 54) (41 + s.length + 54)] := by
  simp only [gTailToks, gLitStart, constPrefixToks, tokAt, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.drop, List.map, List.cons_append, List.cons.injEq, LToken.mk.injEq,
    Loc.mk.injEq, and_true, true_and]
  omega

theorem final_false {src : LexSource} (s : String)
    (hloc : ∀ a b, a ≤ 95 + s.length → b ≤ 95 + s.length → src.loc a b = ⟨a, b⟩) :
    gSufArrAt src (41 + s.length)
      ((gPrefixArrAt src).push ⟨.int s, src.loc 41 (41 + s.length + 0)⟩) = gConstToks false s := by
  rw [gConstToks, gTail_false]
  unfold gSufArrAt gPrefixArrAt
  apply Array.toList_inj.mp
  simp (disch := omega) only [Array.toList_push, hloc, gPrefixToks, tokAt, Nat.add_zero,
    List.cons_append, List.nil_append]

theorem gTail_true (s : String) :
    gTailToks true s =
      [tokAt .minus 41 42, tokAt (.int s) 42 (42 + s.length),
       tokAt .semi (42 + s.length) (42 + s.length + 1),
       tokAt .sharp (42 + s.length + 2) (42 + s.length + 3),
       tokAt .lbracket (42 + s.length + 3) (42 + s.length + 4),
       tokAt (.ident "export") (42 + s.length + 4) (42 + s.length + 10),
       tokAt .equal (42 + s.length + 11) (42 + s.length + 12),
       tokAt (.string [114, 117, 110]) (42 + s.length + 13) (42 + s.length + 18),
       tokAt .rbracket (42 + s.length + 18) (42 + s.length + 19),
       tokAt .fn (42 + s.length + 20) (42 + s.length + 22),
       tokAt (.ident "f_0") (42 + s.length + 23) (42 + s.length + 26),
       tokAt .colon (42 + s.length + 26) (42 + s.length + 27),
       tokAt (.ident "t_0") (42 + s.length + 28) (42 + s.length + 31),
       tokAt .lparen (42 + s.length + 31) (42 + s.length + 32),
       tokAt .rparen (42 + s.length + 32) (42 + s.length + 33),
       tokAt .arrow (42 + s.length + 34) (42 + s.length + 36),
       tokAt (.ident "i32") (42 + s.length + 37) (42 + s.length + 40),
       tokAt .lbrace (42 + s.length + 41) (42 + s.length + 42),
       tokAt (.ident "g_0") (42 + s.length + 47) (42 + s.length + 50),
       tokAt .semi (42 + s.length + 50) (42 + s.length + 51),
       tokAt .rbrace (42 + s.length + 52) (42 + s.length + 53),
       tokAt .eof (42 + s.length + 54) (42 + s.length + 54)] := by
  simp only [gTailToks, gLitStart, constPrefixToks, tokAt, ↓reduceIte,
    List.nil_append, List.drop, List.map, List.cons_append, List.cons.injEq, LToken.mk.injEq,
    Loc.mk.injEq, and_true, true_and]
  omega

theorem final_true {src : LexSource} (s : String)
    (hloc : ∀ a b, a ≤ 96 + s.length → b ≤ 96 + s.length → src.loc a b = ⟨a, b⟩) :
    gSufArrAt src (42 + s.length)
      (((gPrefixArrAt src).push ⟨.minus, src.loc 41 42⟩).push
        ⟨.int s, src.loc 42 (42 + s.length + 0)⟩) = gConstToks true s := by
  rw [gConstToks, gTail_true]
  unfold gSufArrAt gPrefixArrAt
  apply Array.toList_inj.mp
  simp (disch := omega) only [Array.toList_push, hloc, gPrefixToks, tokAt, Nat.add_zero,
    List.cons_append, List.nil_append]

theorem lex_glit (neg : Bool) (n : Nat) :
    lex (String.ofList (GP ++ litChars neg (toString n).toList ++ GS)).toUTF8 =
      .ok (gConstToks neg (toString n)) := by
  have hds : DecRun (toString n).toList := decRun_toString n
  obtain ⟨d0, ds', hdd⟩ : ∃ d0 ds', (toString n).toList = d0 :: ds' := by
    cases h : (toString n).toList with
    | nil => exact absurd h hds.1
    | cons a b => exact ⟨a, b, rfl⟩
  have hd0 : isDigit d0 = true := hds.2 d0 (by rw [hdd]; simp)
  set ds := (toString n).toList with hdsdef
  set l := GP ++ litChars neg ds ++ GS with hl
  have ha : ascii l = true := by
    simp only [ascii, List.all_eq_true]
    intro c hc
    simp only [hl, litChars, List.mem_append] at hc
    rcases hc with (hc | hc | hc) | hc
    · exact List.all_eq_true.mp (show GP.all (·.toNat < 128) = true by decide) c hc
    · split at hc
      · simp at hc; subst hc; decide
      · simp at hc
    · simpa using digit_ascii (hds.2 c hc)
    · exact List.all_eq_true.mp (show GS.all (·.toNat < 128) = true by decide) c hc
  have hb := toUTF8_ascii ha
  have hbsize : (String.ofList l).toUTF8.size = l.length := by
    show (String.ofList l).toUTF8.data.size = l.length
    rw [← Array.length_toList, hb, List.length_map]
  obtain ⟨d, hd, hdl⟩ := decode_off hb ha l.length 0 #[] (by simp)
  simp only [List.nil_append, List.drop_zero] at hdl
  have hdec : decodeUtf8 (String.ofList l).toUTF8 = .ok d := hd
  let src : LexSource := ⟨d.map (·.1), d.map (·.2), (String.ofList l).toUTF8.size⟩
  have hX : src.chars.toList = l := by simp [src, hdl]
  have hdsize : d.size = l.length := by rw [← Array.length_toList, hdl]; simp
  have hoff : ∀ a, a ≤ l.length → src.off a = a := by
    intro a ha
    show (d.map (·.2))[a]?.getD (String.ofList l).toUTF8.size = a
    rcases Nat.lt_or_ge a l.length with h | h
    · rw [Array.getElem?_map, ← Array.getElem?_toList, hdl]
      simp [h]
    · have : a = l.length := by omega
      subst this
      rw [Array.getElem?_eq_none (by simp [hdsize]),
        Option.getD_none, hbsize]
  have hloc : ∀ a b, a ≤ l.length → b ≤ l.length → src.loc a b = ⟨a, b⟩ := by
    intro a b ha hb'; simp [LexSource.loc, hoff a ha, hoff b hb']
  have hlen : l.length = 95 + (if neg then 1 else 0) + ds.length := by
    simp only [hl, litChars, List.length_append, GP_length, GS_length]
    split <;> simp <;> omega
  have hL : ds.length = (toString n).length := String.length_toList
  have hstr : String.ofList ds = toString n := String.ofList_toList
  simp only [lex, hdec, bind, Except.bind]
  show Lex.run src (d.size + 2) 0 #[] = _
  clear_value src
  cases neg with
  | false =>
    have hX1 : src.chars.toList = GP ++ d0 :: (ds' ++ GS) := by
      rw [hX, hl]; simp [litChars, hdd]
    have hX2 : src.chars.toList = GP ++ ds ++ ';' :: GS.tail := by
      rw [hX, hl, GS_cons]; simp [litChars]
    have hX3 : src.chars.toList = (GP ++ ds) ++ GS := by rw [hX, hl]; simp [litChars]
    have hd0s : d0 ≠ ' ' ∧ d0 ≠ '\t' := by
      constructor <;> (rintro rfl; exact absurd hd0 (by decide))
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen
    have hint := step_int (src := src) hds (by decide : IntStop ';') hX2
    rw [GP_length] at hint
    rw [show d.size + 2 = ((ds.length + 39) + 33 + 1) + 24 by omega,
      run_gprefix hX1 hd0s.1 hd0s.2, run_tok hint (by simp),
      show 41 + ds.length = (GP ++ ds).length + 0 by
        rw [List.length_append, GP_length, Nat.add_zero],
      run_gsuffix hX3]
    rw [show (GP ++ ds).length = 41 + ds.length by rw [List.length_append, GP_length], hstr, hL]
    exact congrArg Except.ok (final_false _ (fun a b ha hb => hloc a b (by omega) (by omega)))
  | true =>
    have hXp : src.chars.toList = GP ++ '-' :: (ds ++ GS) := by rw [hX, hl]; simp [litChars]
    have hXm : src.chars.toList = GP ++ ['-'] ++ d0 :: (ds' ++ GS) := by
      rw [hX, hl]; simp [litChars, hdd]
    have hX2 : src.chars.toList = (GP ++ ['-']) ++ ds ++ ';' :: GS.tail := by
      rw [hX, hl, GS_cons]; simp [litChars]
    have hX3 : src.chars.toList = (GP ++ ['-'] ++ ds) ++ GS := by rw [hX, hl]; simp [litChars]
    simp only [↓reduceIte] at hlen
    have hint := step_int (src := src) hds (by decide : IntStop ';') hX2
    rw [show (GP ++ ['-']).length = 42 by rw [List.length_append, GP_length]; rfl] at hint
    rw [show d.size + 2 = (((ds.length + 39) + 33 + 1) + 1) + 24 by omega,
      run_gprefix hXp (by decide) (by decide), run_tok (gstep_minus hd0 hXm) (by simp),
      run_tok hint (by simp),
      show 42 + ds.length = (GP ++ ['-'] ++ ds).length + 0 by
        rw [List.length_append, List.length_append, GP_length, Nat.add_zero]; rfl,
      run_gsuffix hX3]
    rw [show (GP ++ ['-'] ++ ds).length = 42 + ds.length by
      rw [List.length_append, List.length_append, GP_length]; rfl, hstr, hL]
    exact congrArg Except.ok (final_true _ (fun a b ha hb => hloc a b (by omega) (by omega)))


theorem gConstText_eq (b : BitVec 32) :
    gConstText b = String.ofList
      (GP ++ litChars (decide (b.toInt < 0)) (toString b.toInt.natAbs).toList ++ GS) := by
  rw [← String.ofList_toList (s := gConstText b)]
  congr 1
  simp only [gConstText, litText, Decompile.Literal.intSpelling, String.toList_append, litChars]
  by_cases hneg : b.toInt < 0
  · have hn : (-b.toInt).toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, decide_true, hn, String.toList_append]
    rfl
  · have hn : b.toInt.toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, decide_false, Bool.false_eq_true, hn, List.nil_append]
    rfl

/-- **The production `lex` of the constant-global template** for every `i32` constant. -/
theorem lex_gConstText (b : BitVec 32) :
    lex (Decompile.Param.gConstText b).toUTF8 =
      .ok (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) := by
  rw [gConstText_eq]
  exact lex_glit _ _

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstLex
