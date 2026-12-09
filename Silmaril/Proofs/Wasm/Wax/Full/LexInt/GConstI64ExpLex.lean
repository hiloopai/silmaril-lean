module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64Lex
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Thms

@[expose] public section

/-! # The production `lex` of the exported `i64` constant-global template

`gConstI64ExpText b n` is `EH ++ expLit n ++ EM ++ literal ++ G64S`, ASCII:
* `EH`: `type t_0 = fn() -> i64;\n#[export = `, 35 scalars, lexed from 0 by `run_head`
  (21 production steps);
* `expLit n`: the rendered export name, `Render.stringLit` of `n`'s UTF-8 bytes. Its length
  `expLitLen n` depends on `n`. It is one `STRING n.toUTF8.toList` token
  (`StringLit.step_stringLit`), whatever the name: quotes, backslashes, control and non-ASCII
  bytes are escaped by the printer and read back by the string sub-lexer;
* `EM`: `]\nconst g_0: i64 = `, 19 scalars, lexed at any offset by `run_mid` (11 steps);
* the literal, as in `GConstLex`: an optional `-`, then `INT` (stop `;`);
* `G64S`: `GConstI64Lex.run_g64suffix`, unchanged (the unexported `i64` template's suffix).

Decoding gives scalar offsets equal to indices (`ConstLex.decode_off`), so every location is the
index range, shifted by `expLitLen n` after the name. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64ExpLex

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstLex Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64Lex
open Silmaril.Wasm.Wax.Full.Decompile.Param
open DU

/-! ## The text -/

/-- The text before the export name: 35 ASCII scalars. -/
def headText : String := "type t_0 = fn() -> i64;\n#[export = "

/-- The text between the export name and the literal: 19 ASCII scalars. -/
def midText : String := "]\nconst g_0: i64 = "

abbrev EH : List Char := headText.toList
abbrev EM : List Char := midText.toList

theorem EH_length : EH.length = 35 := by decide
theorem EM_length : EM.length = 19 := by decide

/-- The 13 head tokens with `src.loc` locations. -/
def headArrAt (src : LexSource) : Array LToken :=
  #[⟨.type_, src.loc 0 4⟩, ⟨.ident "t_0", src.loc 5 8⟩, ⟨.equal, src.loc 9 10⟩,
    ⟨.fn, src.loc 11 13⟩, ⟨.lparen, src.loc 13 14⟩, ⟨.rparen, src.loc 14 15⟩,
    ⟨.arrow, src.loc 16 18⟩, ⟨.ident "i64", src.loc 19 22⟩, ⟨.semi, src.loc 22 23⟩,
    ⟨.sharp, src.loc 24 25⟩, ⟨.lbracket, src.loc 25 26⟩, ⟨.ident "export", src.loc 26 32⟩,
    ⟨.equal, src.loc 33 34⟩]

/-- **The head:** 21 production steps from index 0 reach the export name at index 35. -/
theorem run_head {src : LexSource} {X : List Char} (hX0 : src.chars.toList = EH ++ '"' :: X)
    (f : Nat) : Lex.run src (f + 21) 0 #[] = Lex.run src f 35 (headArrAt src) := by
  have hX : src.chars.toList = ([] : List Char) ++ (EH ++ ['"']) ++ X := by simpa using hX0
  show Lex.run src (f + 21) (([] : List Char).length + 0) #[] = _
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
  rw [run_tok (cident hX 19 22 "i64" (c0 := 'i') (rest := ['6', '4']) (c := ';')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 22 23 (s := ";") (t := .semi) (c0 := ';') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 23 24 (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 24 25 (s := "#") (t := .sharp) (c0 := '#') (rest := [])
      (c := '[') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 25 26 (s := "[") (t := .lbracket) (c0 := '[') (rest := [])
      (c := 'e') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cident hX 26 32 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 32 1 33 (by decide) (c := '=') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 33 34 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 34 1 35 (by decide) (c := '"') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rfl

/-- The 10 middle tokens, pushed onto `acc`, with `src.loc` locations from `k`. -/
def midArrAt (src : LexSource) (k : Nat) (acc : Array LToken) : Array LToken :=
  let a := acc
  let a := a.push ⟨.rbracket, src.loc (k + 0) (k + 1)⟩
  let a := a.push ⟨.const, src.loc (k + 2) (k + 7)⟩
  let a := a.push ⟨.ident "g_0", src.loc (k + 8) (k + 11)⟩
  let a := a.push ⟨.colon, src.loc (k + 11) (k + 12)⟩
  let a := a.push ⟨.ident "i64", src.loc (k + 13) (k + 16)⟩
  let a := a.push ⟨.equal, src.loc (k + 17) (k + 18)⟩
  a

/-- **The middle:** from the `]` after the name, 11 production steps reach the literal. -/
theorem run_mid {src : LexSource} {A X' : List Char} {x0 : Char}
    (hX0 : src.chars.toList = A ++ EM ++ x0 :: X') (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') (f : Nat)
    (acc : Array LToken) :
    Lex.run src (f + 11) (A.length + 0) acc = Lex.run src f (A.length + 19) (midArrAt src A.length acc) := by
  have hX : src.chars.toList = A ++ EM ++ (x0 :: X') := hX0
  rw [run_tok (cfixed hX 0 1 (s := "]") (t := .rbracket) (c0 := ']') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cnewline hX 1 2 (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 2 7 (s := "const") (t := .const) (c0 := 'c')
      (rest := ['o', 'n', 's', 't'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 7 1 8 (by decide) (c := 'g') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 8 11 "g_0" (c0 := 'g') (rest := ['_', '0']) (c := ':')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (cfixed hX 11 12 (s := ":") (t := .colon) (c0 := ':') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 12 1 13 (by decide) (c := 'i') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cident hX 13 16 "i64" (c0 := 'i') (rest := ['6', '4']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (cspaces hX 16 1 17 (by decide) (c := '=') (by decide) (by decide)
      (by decide) (by decide) (by decide))]
  rw [run_tok (cfixed hX 17 18 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  have hlast : Lex.step src (A.length + 18) = .ok (none, A.length + 19) := by
    have hsplit : src.chars.toList = (A ++ EM.take 18) ++ List.replicate 1 ' ' ++ x0 :: X' := by
      rw [hX0]
      have : EM = EM.take 18 ++ List.replicate 1 ' ' := by decide
      conv_lhs => rw [this]
      simp
    have := step_spaces (src := src) (n := 1) (by decide) hsplit h1 h2
    rwa [List.length_append, List.length_take_of_le (by rw [EM_length]; decide)] at this
  rw [run_skip hlast]
  rfl

/-! ## The literal and the whole text -/

theorem step_minus_at {src : LexSource} {pre X : List Char} {d0 : Char} (hd : isDigit d0 = true)
    (hX : src.chars.toList = pre ++ ['-'] ++ d0 :: X) :
    Lex.step src pre.length = .ok (some ⟨.minus, src.loc pre.length (pre.length + 1)⟩,
      pre.length + 1) := by
  have hbs : d0 ≠ '\\' := by rintro rfl; exact absurd hd (by decide)
  have := step_fixed (src := src) (pre := pre) (post := X) (s := "-") (t := .minus) (c0 := '-')
    (rest := []) (c := d0) (by decide) (by decide) hX (by decide) (by simpa using hbs)
    (noLonger_digit hd) (identShort_minus d0)
  simpa using this

theorem final_exp64 {src : LexSource} (n : String) (neg : Bool) (s : String)
    (hloc : ∀ a b, a ≤ 108 + expLitLen n + (if neg then 1 else 0) + s.length →
      b ≤ 108 + expLitLen n + (if neg then 1 else 0) + s.length → src.loc a b = ⟨a, b⟩) :
    g64SufArrAt src (54 + expLitLen n + (if neg then 1 else 0) + s.length)
      ((if neg then
          (midArrAt src (35 + expLitLen n) ((headArrAt src).push
            ⟨.string n.toUTF8.toList, src.loc 35 (35 + expLitLen n)⟩)).push
            ⟨.minus, src.loc (54 + expLitLen n) (54 + expLitLen n + 1)⟩
        else midArrAt src (35 + expLitLen n) ((headArrAt src).push
            ⟨.string n.toUTF8.toList, src.loc 35 (35 + expLitLen n)⟩)).push
        ⟨.int s, src.loc (54 + expLitLen n + (if neg then 1 else 0))
          (54 + expLitLen n + (if neg then 1 else 0) + s.length)⟩) =
      gConstI64ExpToks n neg s := by
  rw [gConstI64ExpToks]
  unfold g64SufArrAt midArrAt headArrAt
  apply Array.toList_inj.mp
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hloc <;>
  · simp (disch := omega) only [Array.toList_push, hloc, gI64ExpHeadToks, gI64ExpMidToks, gI64ExpTailToks,
      tokAt, Nat.add_zero, List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte]

theorem lex_explit (n : String) (neg : Bool) (k : Nat) :
    lex (String.ofList (EH ++ (expLit n).toList ++ EM ++ litChars neg (toString k).toList ++
      G64S)).toUTF8 = .ok (gConstI64ExpToks n neg (toString k)) := by
  have hds : DecRun (toString k).toList := decRun_toString k
  obtain ⟨d0, ds', hdd⟩ : ∃ d0 ds', (toString k).toList = d0 :: ds' := by
    cases h : (toString k).toList with
    | nil => exact absurd h hds.1
    | cons a b => exact ⟨a, b, rfl⟩
  have hd0 : isDigit d0 = true := hds.2 d0 (by rw [hdd]; simp)
  have hSLc : (expLit n).toList = '"' :: (expLit n).toList.tail := by
    rw [expLit, StringLit.stringLit_toList]; rfl
  set ds := (toString k).toList with hdsdef
  set SL := (expLit n).toList with hSL
  set l := EH ++ SL ++ EM ++ litChars neg ds ++ G64S with hl
  have ha : ascii l = true := by
    simp only [ascii, List.all_eq_true]
    intro c hc
    simp only [hl, litChars, List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc | hc) | hc
    · exact List.all_eq_true.mp (show EH.all (·.toNat < 128) = true by decide) c hc
    · simpa using StringLit.stringLit_ascii n.toUTF8.toList c hc
    · exact List.all_eq_true.mp (show EM.all (·.toNat < 128) = true by decide) c hc
    · split at hc
      · simp at hc; subst hc; decide
      · simp at hc
    · simpa using digit_ascii (hds.2 c hc)
    · exact List.all_eq_true.mp (show G64S.all (·.toNat < 128) = true by decide) c hc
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
  have hℓ : SL.length = expLitLen n := String.length_toList
  have hlen : l.length = 108 + expLitLen n + (if neg then 1 else 0) + ds.length := by
    simp only [hl, litChars, List.length_append, EH_length, EM_length, G64S_length, hℓ]
    split <;> simp <;> omega
  have hL : ds.length = (toString k).length := String.length_toList
  have hstr : String.ofList ds = toString k := String.ofList_toList
  have hXh : src.chars.toList = EH ++ '"' :: (SL.tail ++ (EM ++ litChars neg ds ++ G64S)) := by
    rw [hX, hl, hSLc]; simp
  have hXs : src.chars.toList =
      EH ++ (Render.stringLit n.toUTF8.toList).toList ++ (EM ++ litChars neg ds ++ G64S) := by
    rw [hX, hl]; simp [hSL, expLit]
  have hstep := StringLit.step_stringLit (src := src) n.toUTF8.toList hXs
  rw [EH_length] at hstep
  have hsl : (Render.stringLit n.toUTF8.toList).length = expLitLen n := rfl
  rw [hsl] at hstep
  have hA : (EH ++ SL).length = 35 + expLitLen n := by
    rw [List.length_append, EH_length, hℓ]
  simp only [lex, hdec, bind, Except.bind]
  show Lex.run src (d.size + 2) 0 #[] = _
  clear_value src
  cases neg with
  | false =>
    have hXm : src.chars.toList = (EH ++ SL) ++ EM ++ d0 :: (ds' ++ G64S) := by
      rw [hX, hl]; simp [litChars, hdd]
    have hX2 : src.chars.toList = (EH ++ SL ++ EM) ++ ds ++ ';' :: G64S.tail := by
      rw [hX, hl, G64S_cons]; simp [litChars]
    have hX3 : src.chars.toList = (EH ++ SL ++ EM ++ ds) ++ G64S := by
      rw [hX, hl]; simp [litChars]
    have hd0s : d0 ≠ ' ' ∧ d0 ≠ '\t' := by
      constructor <;> (rintro rfl; exact absurd hd0 (by decide))
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen
    have hint := step_int (src := src) hds (by decide : IntStop ';') hX2
    have hB : (EH ++ SL ++ EM).length = 54 + expLitLen n := by
      rw [List.length_append, hA, EM_length]; omega
    rw [hB] at hint
    have hfuel : d.size + 2 = (((((ds.length + expLitLen n + 43) + 33) + 1) + 11) + 1) + 21 := by
      rw [hdsize, hlen]
      omega
    rw [hfuel,
      run_head hXh, run_tok hstep (by simp),
      show 35 + expLitLen n = (EH ++ SL).length + 0 by rw [hA, Nat.add_zero],
      run_mid hXm hd0s.1 hd0s.2, hA,
      show 35 + expLitLen n + 19 = 54 + expLitLen n by omega, run_tok hint (by simp),
      show 54 + expLitLen n + ds.length = (EH ++ SL ++ EM ++ ds).length + 0 by
        rw [List.length_append, hB, Nat.add_zero],
      run_g64suffix hX3]
    rw [show (EH ++ SL ++ EM ++ ds).length = 54 + expLitLen n + 0 + ds.length by
        rw [List.length_append, hB]; rfl, hstr, hL]
    exact congrArg Except.ok (final_exp64 n false _ (fun a b ha hb => hloc a b
      (by simp only [Bool.false_eq_true, ↓reduceIte] at ha; rw [hlen, hL]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte] at hb; rw [hlen, hL]; omega)))
  | true =>
    have hXm : src.chars.toList = (EH ++ SL) ++ EM ++ '-' :: (ds ++ G64S) := by
      rw [hX, hl]; simp [litChars]
    have hXmin : src.chars.toList = (EH ++ SL ++ EM) ++ ['-'] ++ d0 :: (ds' ++ G64S) := by
      rw [hX, hl]; simp [litChars, hdd]
    have hX2 : src.chars.toList = (EH ++ SL ++ EM ++ ['-']) ++ ds ++ ';' :: G64S.tail := by
      rw [hX, hl, G64S_cons]; simp [litChars]
    have hX3 : src.chars.toList = (EH ++ SL ++ EM ++ ['-'] ++ ds) ++ G64S := by
      rw [hX, hl]; simp [litChars]
    simp only [↓reduceIte] at hlen
    have hB : (EH ++ SL ++ EM).length = 54 + expLitLen n := by
      rw [List.length_append, hA, EM_length]; omega
    have hmin := step_minus_at hd0 hXmin
    rw [hB] at hmin
    have hint := step_int (src := src) hds (by decide : IntStop ';') hX2
    have hB' : (EH ++ SL ++ EM ++ ['-']).length = 54 + expLitLen n + 1 := by
      rw [List.length_append, hB]; rfl
    rw [hB'] at hint
    have hfuel : d.size + 2 =
        ((((((ds.length + expLitLen n + 43) + 33) + 1) + 1) + 11) + 1) + 21 := by
      rw [hdsize, hlen]; omega
    rw [hfuel,
      run_head hXh, run_tok hstep (by simp),
      show 35 + expLitLen n = (EH ++ SL).length + 0 by rw [hA, Nat.add_zero],
      run_mid hXm (by decide) (by decide), hA,
      show 35 + expLitLen n + 19 = 54 + expLitLen n by omega, run_tok hmin (by simp),
      run_tok hint (by simp),
      show 54 + expLitLen n + 1 + ds.length = (EH ++ SL ++ EM ++ ['-'] ++ ds).length + 0 by
        rw [List.length_append, hB']; rfl,
      run_g64suffix hX3]
    rw [show (EH ++ SL ++ EM ++ ['-'] ++ ds).length = 54 + expLitLen n + 1 + ds.length by
        rw [List.length_append, hB'], hstr, hL]
    exact congrArg Except.ok (final_exp64 n true _ (fun a b ha hb => hloc a b
      (by simp only [↓reduceIte] at ha; rw [hlen, hL]; omega)
      (by simp only [↓reduceIte] at hb; rw [hlen, hL]; omega)))

theorem gConstI64ExpText_eq (b : BitVec 64) (n : String) :
    gConstI64ExpText b n = String.ofList
      (EH ++ (expLit n).toList ++ EM ++
        litChars (decide (b.toInt < 0)) (toString b.toInt.natAbs).toList ++ G64S) := by
  rw [← String.ofList_toList (s := gConstI64ExpText b n)]
  congr 1
  simp only [gConstI64ExpText, Decompile.Literal.intSpelling, String.toList_append, litChars]
  by_cases hneg : b.toInt < 0
  · have hn : (-b.toInt).toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, decide_true, hn, String.toList_append]
    simp [EH, EM, G64S, headText, midText, g64SufText]
  · have hn : b.toInt.toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, decide_false, Bool.false_eq_true, hn, List.nil_append]
    simp [EH, EM, G64S, headText, midText, g64SufText]

/-- **The production `lex` of the exported constant-global template**, for every `i64` constant
and every export name. -/
theorem lex_gConstI64ExpText (b : BitVec 64) (n : String) :
    lex (gConstI64ExpText b n).toUTF8 =
      .ok (gConstI64ExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) := by
  rw [gConstI64ExpText_eq]
  exact lex_explit _ _ _

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64ExpLex
