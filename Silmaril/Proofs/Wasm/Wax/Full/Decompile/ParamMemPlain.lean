module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFieldRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
public import Silmaril.Wasm.Wax.Full.LexInt.Thms
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: one plain memory field round-trips through render, lex and parse -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Lex
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex (noLonger_digit)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call (digit_facts)
open Silmaril.Wasm.Wax.Full.Decompile (Convert.memField Convert.memName Convert.exportAttrs)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
  (identOk_head seg_ident identOk_ascii asc_append)

/-! ## The parser's literal reader on a decimal spelling -/

theorem hexVal_digitChar {d : Nat} (h : d < 10) : Parse.hexVal d.digitChar = some d := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
    d = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Nat.digitChar 0 = '0' from Nat.digitChar_eq_zero.mpr rfl]; decide
  · rw [show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]; decide
  · rw [show Nat.digitChar 2 = '2' from Nat.digitChar_eq_two.mpr rfl]; decide
  · rw [show Nat.digitChar 3 = '3' from Nat.digitChar_eq_three.mpr rfl]; decide
  · rw [show Nat.digitChar 4 = '4' from Nat.digitChar_eq_four.mpr rfl]; decide
  · rw [show Nat.digitChar 5 = '5' from Nat.digitChar_eq_five.mpr rfl]; decide
  · rw [show Nat.digitChar 6 = '6' from Nat.digitChar_eq_six.mpr rfl]; decide
  · rw [show Nat.digitChar 7 = '7' from Nat.digitChar_eq_seven.mpr rfl]; decide
  · rw [show Nat.digitChar 8 = '8' from Nat.digitChar_eq_eight.mpr rfl]; decide
  · rw [show Nat.digitChar 9 = '9' from Nat.digitChar_eq_nine.mpr rfl]; decide

/-- The decimal step of `digitsVal 10`. -/
def step (acc : Nat) (c : Char) : Option Nat := do
  let d ← Parse.hexVal c
  if d < 10 then some (acc * 10 + d) else none

theorem fold_toDigits (n : Nat) : (Nat.toDigits 10 n).foldlM step 0 = some n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      simp [step, hexVal_digitChar h, h]
    · rename_i h
      have hd : n % 10 < 10 := Nat.mod_lt n (by decide)
      rw [List.foldlM_append, ih (n / 10) (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, step,
        hexVal_digitChar hd, hd, ite_true]
      congr 1
      omega

theorem toList_toString (n : Nat) : (toString n).toList = Nat.toDigits 10 n := by
  show (Nat.repr n).toList = _
  rw [Nat.toList_repr]

theorem stripUnderscores_toString (n : Nat) : stripUnderscores (toString n) = toString n := by
  apply String.ext
  rw [stripUnderscores, String.toList_ofList, List.filter_eq_self]
  intro c hc
  rw [toList_toString] at hc
  have hdig := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [decide_eq_true_eq]
  rintro rfl
  exact absurd hdig (by decide)

theorem intTokenValue_toString (n : Nat) : intTokenValue (toString n) = some n := by
  unfold intTokenValue
  simp only [stripUnderscores_toString]
  unfold digitsVal
  rw [toList_toString]
  split
  · rename_i rest h
    have hm : 'x' ∈ Nat.toDigits 10 n := by rw [h]; simp
    exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm) (by decide)
  · simp only [List.isEmpty_iff, Nat.toDigits_ne_nil, ↓reduceIte]
    exact fold_toDigits n

/-- **The parser reads the decimal spelling of a `u64` back.** -/
theorem u64OfIntLiteral_toString (v : UInt64) : u64OfIntLiteral? (toString v.toNat) = some v := by
  unfold u64OfIntLiteral?
  rw [intTokenValue_toString]
  simp [v.toNat_lt]

/-! ## Parse -/

theorem frun_u64Int {ts : Array LToken} {i : Nat} {v : UInt64} {r : List Token}
    (h : (KL ts).drop i = .int (toString v.toNat) :: r) :
    frun (u64Int ts) i = .ok (v, i + 1) := by
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  simp only [u64Int, frun_bind, hpk, htok, ha, u64OfIntLiteral_toString, frun_pure]

theorem frun_memLimits {ts : Array LToken} {i : Nat} {lo : UInt64} {hi : Option UInt64}
    {r : List Token} (h : (KL ts).drop i = limToks lo hi ++ r) :
    frun (memLimits ts) i = .ok ((lo, hi), i + (limToks lo hi).length) := by
  cases hi with
  | none =>
    have h0 : (KL ts).drop i = .lbracket :: .int (toString lo.toNat) :: .rbracket :: r := by
      rw [h]; simp [limToks]
    obtain ⟨_, he⟩ := frun_expect (w := "'['") h0
    have h1 := fdrop_succ h0
    have h2 := fdrop_succ h1
    obtain ⟨_, he2⟩ := frun_expect (w := "']'") h2
    simp only [memLimits, frun_bind, he, frun_u64Int h1, frun_accept_no (u := .comma) h2 (by simp),
      Bool.false_eq_true, ↓reduceIte, frun_pure, he2]
    simp [limToks]
  | some hv =>
    have h0 : (KL ts).drop i = .lbracket :: .int (toString lo.toNat) :: .comma ::
        .int (toString hv.toNat) :: .rbracket :: r := by
      rw [h]; simp [limToks]
    obtain ⟨_, he⟩ := frun_expect (w := "'['") h0
    have h1 := fdrop_succ h0
    have h2 := fdrop_succ h1
    have h3 := fdrop_succ h2
    have h4 := fdrop_succ h3
    obtain ⟨_, he4⟩ := frun_expect (w := "']'") h4
    simp only [memLimits, frun_bind, he, frun_u64Int h1, frun_accept_yes h2, ↓reduceIte, frun_map,
      frun_u64Int h3, he4, frun_pure]
    simp [limToks]

theorem frun_addressType {ts : Array LToken} {i : Nat} {a : AddrType} {r : List Token}
    (h : (KL ts).drop i = .ident (atName a) :: r) :
    frun (addressType ts) i = .ok (a, i + 1) := by
  obtain ⟨l, hi⟩ := frun_ident h
  cases a <;> simp only [addressType, frun_bind, hi, atName, frun_pure]

/-- **The memory line** read by production `moduleField`. -/
theorem fieldCursor_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    FieldCursor (memToks x a lo hi) 2 (memTarget x a lo hi) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .memory :: .ident x :: .colon :: .ident (atName a) ::
      (limToks lo hi ++ .semi :: r) := by rw [h]; simp [memToks]
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, -⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨lt0, hpk0, htok0⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨_, ha0, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨lx, hx⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨_, hc⟩ := frun_expect (w := "':'") h2
  have h3 := fdrop_succ h2
  have hat := frun_addressType h3
  have h4 := fdrop_succ h3
  have hlim := frun_memLimits h4
  have h5 : (KL ts).drop (i + 1 + 1 + 1 + 1 + (limToks lo hi).length) = .semi :: r := by
    have := fdrop_add (l := limToks lo hi) (r := .semi :: r) h4
    simpa [Nat.add_assoc] using this
  have hpk4 : frun (peek ts) (i + 1 + 1 + 1 + 1) = .ok (.lbracket, i + 1 + 1 + 1 + 1) := by
    apply frun_peek (r := (limToks lo hi).tail ++ .semi :: r)
    rw [h4]
    cases hi <;> simp [limToks]
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';' or '{'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + (limToks lo hi).length + 1)
  refine ⟨⟨.memory ⟨x, lx⟩ a (some (lo, hi)) none false [] [], sp⟩, ?_, ?_⟩
  · have hlen : i + 1 + 1 + 1 + 1 + (limToks lo hi).length + 1 =
        i + (memToks x a lo hi).length := by simp [memToks]; omega
    rw [← hlen, show k + 2 = (k + 1) + 1 by omega]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2,
      frun_attrList_none (n := k) h0 (by simp), definition, hpk0, htok0, ha0, hx, hc, hat, hpk4,
      beq_self_eq_true, ↓reduceIte, frun_map, hlim, frun_peek h5,
      frun_accept_no (u := .shared) h5 (by simp), frun_accept_no (u := .lbrace) h5 (by simp),
      Bool.false_eq_true, hsemi, List.isEmpty_nil, hsp, frun_pure,
      show (Token.semi == Token.pagesize) = false by decide]
  · simp [relocLocatedField, relocField, memTarget, relocIdent]

theorem memSeg_ok (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    (memSeg x a lo hi).Ok :=
  ⟨⟨.memory, _, rfl, by simp, rfl⟩, by simp [memSeg, memToks]; omega, fieldCursor_mem x a lo hi⟩

/-! ## Lex -/

theorem toString_head (n : Nat) :
    ∃ d rest, (toString n).toList = d :: rest ∧ isDigit d = true := by
  obtain ⟨hne, hall⟩ := decRun_toString n
  cases hl : (toString n).toList with
  | nil => exact absurd hl hne
  | cons d rest => exact ⟨d, rest, rfl, hall d (by rw [hl]; simp)⟩

theorem toString_pos (n : Nat) : 0 < (toString n).length := by
  obtain ⟨d, rest, hl, -⟩ := toString_head n
  rw [← String.length_toList, hl]; simp

/-- **The `INT` token of `toString n`**, before an `IntStop` scalar. -/
theorem seg_nat {src : LexSource} {pre post : List Char} {c : Char} (n : Nat) (hc : IntStop c)
    (h : src.chars.toList = pre ++ (toString n).toList ++ c :: post) :
    RunSeg src pre.length (pre.length + (toString n).length) 1 [.int (toString n)] := by
  have hs := step_nat (src := src) n hc h
  rw [String.length_toList] at hs
  exact RunSeg.tok hs (by have := toString_pos n; omega) (by simp)

theorem seg_lbracket {src : LexSource} {pre post : List Char} {d : Char} (hd : isDigit d = true)
    (h : src.chars.toList = pre ++ ['['] ++ d :: post) :
    RunSeg src pre.length (pre.length + 1) 1 [.lbracket] :=
  seg_fixed (s := "[") (c0 := '[') (rest := []) rfl (by decide) h (by decide)
    (by simpa using (digit_facts hd).2.2) (noLonger_digit hd)
    (by simp [IdentShort, idStart, Identifier.asciiStart]) (by decide)

/-- **The limits**, followed by `;`. -/
theorem seg_lim {src : LexSource} (lo : UInt64) (hi : Option UInt64) (pre post : List Char)
    (h : src.chars.toList = pre ++ (limText lo hi).toList ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (limText lo hi).length) n (limToks lo hi) := by
  obtain ⟨d0, r0, hl0, hd0⟩ := toString_head lo.toNat
  have hL : (toString lo.toNat).toList.length = (toString lo.toNat).length := String.length_toList
  cases hi with
  | none =>
    have hT : (limText lo none).toList = '[' :: (toString lo.toNat).toList ++ [']'] := by
      simp [limText, String.toList_append]
    rw [hT] at h
    have s1 := seg_lbracket (src := src) (pre := pre) (post := r0 ++ ']' :: ';' :: post) hd0
      (by rw [h, hl0]; simp)
    have s2 := seg_nat (src := src) (pre := pre ++ ['[']) (post := ';' :: post) lo.toNat
      (by decide : IntStop ']') (by rw [h]; simp)
    have s3 := seg_fixed (src := src) (s := "]") (t := .rbracket) (c0 := ']') (rest := [])
      (c := ';') (pre := pre ++ ['['] ++ (toString lo.toNat).toList) (post := post) rfl
      (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [List.length_append, List.length_cons, List.length_nil, hL] at s1 s2 s3
    refine ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)).congr rfl ?_ rfl
      (by simp [limToks])⟩
    have := congrArg List.length hT
    simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil,
      hL] at this
    omega
  | some hv =>
    obtain ⟨d1, r1, hl1, hd1⟩ := toString_head hv.toNat
    have hH : (toString hv.toNat).toList.length = (toString hv.toNat).length :=
      String.length_toList
    have hT : (limText lo (some hv)).toList = '[' :: (toString lo.toNat).toList ++
        ',' :: ' ' :: (toString hv.toNat).toList ++ [']'] := by
      simp [limText, String.toList_append]
    rw [hT] at h
    have s1 := seg_lbracket (src := src) (pre := pre)
      (post := r0 ++ ',' :: ' ' :: (toString hv.toNat).toList ++ ']' :: ';' :: post) hd0
      (by rw [h, hl0]; simp)
    have s2 := seg_nat (src := src) (pre := pre ++ ['['])
      (post := ' ' :: (toString hv.toNat).toList ++ ']' :: ';' :: post) lo.toNat
      (by decide : IntStop ',') (by rw [h]; simp)
    have s3 := seg_fixed (src := src) (s := ",") (t := .comma) (c0 := ',') (rest := [])
      (c := ' ') (pre := pre ++ ['['] ++ (toString lo.toNat).toList)
      (post := (toString hv.toNat).toList ++ ']' :: ';' :: post) rfl
      (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hd1' := digit_facts hd1
    have s4 := seg_space (src := src) (pre := pre ++ ['['] ++ (toString lo.toNat).toList ++ [','])
      (d := d1) (post := r1 ++ ']' :: ';' :: post) (by rw [h, hl1]; simp)
      (by rintro rfl; exact absurd hd1 (by decide)) (by rintro rfl; exact absurd hd1 (by decide))
    have s5 := seg_nat (src := src)
      (pre := pre ++ ['['] ++ (toString lo.toNat).toList ++ [',', ' ']) (post := ';' :: post)
      hv.toNat (by decide : IntStop ']') (by rw [h]; simp)
    have s6 := seg_fixed (src := src) (s := "]") (t := .rbracket) (c0 := ']') (rest := [])
      (c := ';') (pre := pre ++ ['['] ++ (toString lo.toNat).toList ++ [',', ' '] ++
        (toString hv.toNat).toList) (post := post) rfl
      (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [List.length_append, List.length_cons, List.length_nil, hL, hH] at s1 s2 s3 s4 s5 s6
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega))
      s3 (by omega)) s4 (by omega)) s5 (by omega)) s6 (by omega)).congr rfl ?_ rfl
      (by simp [limToks])⟩
    have := congrArg List.length hT
    simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil,
      hL, hH] at this
    omega

theorem atName_head (a : AddrType) :
    ∃ c0 rest, (atName a).toList = c0 :: rest ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' := by
  cases a <;> exact ⟨_, _, rfl, by decide, by decide⟩

theorem atName_identOk (a : AddrType) : IdentOk (atName a) ' ' = true := by
  cases a <;> decide

/-- **The memory line** is a context-free lexer segment. -/
theorem textSeg_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : TextSeg (memText x a lo hi) (memToks x a lo hi) := by
  intro src pre X hX
  obtain ⟨n0, nr, hnl, hn1, hn2⟩ := identOk_head hx
  obtain ⟨a0, ar, hal, ha1, ha2⟩ := atName_head a
  have hT : (memText x a lo hi).toList = ['m', 'e', 'm', 'o', 'r', 'y'] ++ ' ' :: x.toList ++
      ':' :: ' ' :: (atName a).toList ++ ' ' :: (limText lo hi).toList ++ [';', '\n'] := by
    simp [memText, String.toList_append]
  rw [hT] at hX
  let L := (limText lo hi).toList
  let A := (atName a).toList
  have s1 := seg_fixed (src := src) (s := "memory") (t := .memory) (c0 := 'm')
    (rest := ['e', 'm', 'o', 'r', 'y']) (c := ' ') (pre := pre)
    (post := x.toList ++ ':' :: ' ' :: A ++ ' ' :: L ++ ';' :: '\n' :: X) rfl (by decide)
    (by rw [hX]; simp [A, L]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := seg_space (src := src) (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y']) (d := n0)
    (post := nr ++ ':' :: ' ' :: A ++ ' ' :: L ++ ';' :: '\n' :: X) (by rw [hX, hnl]; simp [A, L])
    hn1 hn2
  have s3 := seg_ident (src := src) (w := x) (c := ':')
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '])
    (post := ' ' :: A ++ ' ' :: L ++ ';' :: '\n' :: X) hx (by rw [hX]; simp [A, L])
  have s4 := seg_fixed (src := src) (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList)
    (post := A ++ ' ' :: L ++ ';' :: '\n' :: X) rfl (by decide) (by rw [hX]; simp [A, L])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 := seg_space (src := src)
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList ++ [':']) (d := a0) (post := ar ++ ' ' :: L ++ ';' :: '\n' :: X) (by rw [hX, hal]; simp [L])
    ha1 ha2
  have s6 := seg_ident (src := src) (w := atName a) (c := ' ')
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList ++ [':', ' '])
    (post := L ++ ';' :: '\n' :: X) (atName_identOk a) (by rw [hX]; simp [L])
  have s7 := seg_space (src := src)
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList ++ [':', ' '] ++ A) (d := '[')
    (post := L.tail ++ ';' :: '\n' :: X)
    (by rw [hX]; cases hi <;> simp [A, L, limText, String.toList_append]) (by decide) (by decide)
  obtain ⟨n8, s8⟩ := seg_lim (src := src) lo hi
    (pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList ++ [':', ' '] ++ A ++ [' '])
    ('\n' :: X) (by rw [hX]; simp [A])
  have s9 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList ++ [':', ' '] ++ A ++ [' '] ++ L)
    (post := X) rfl (by decide) (by rw [hX]; simp [A, L]) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have s10 := RunSeg.skip (step_newline (src := src)
    (pre := pre ++ ['m', 'e', 'm', 'o', 'r', 'y', ' '] ++ x.toList ++ [':', ' '] ++ A ++ [' '] ++
      L ++ [';']) (post := X) (by rw [hX]; simp [A, L])) (by omega)
  have hxL : x.toList.length = x.length := String.length_toList
  have hAL : A.length = (atName a).length := String.length_toList
  have hLL : L.length = (limText lo hi).length := String.length_toList
  simp only [List.length_append, List.length_cons, List.length_nil, hxL, hAL, hLL]
    at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  have hx0 : x.length = nr.length + 1 := by rw [← hxL, hnl]; simp
  have ha0 : (atName a).length = ar.length + 1 := by rw [← hAL]; simp only [A]; rw [hal]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega))
    s6 (by omega)) s7 (by omega)) s8 (by omega)) s9 (by omega)) s10 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl ?_⟩
  · have hl := congrArg List.length hT
    simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at hl
    rw [hl]; simp only [A, L] at hAL hLL; omega
  · simp [memToks]

/-! ## Render -/

theorem render_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Render.field (memTarget x a lo hi).desc = .ok (memText x a lo hi) := by
  cases a <;> cases hi <;>
  · simp only [memTarget, Render.field, Render.memoryDecl, Render.attributes, List.mapM_nil]
    apply congrArg Except.ok
    apply String.ext
    simp [memText, limText, atName, String.toList_append]

/-! ## ASCII and the contract -/

theorem ascii_toString (n : Nat) : ∀ c ∈ (toString n).toList, c.toNat < 128 := by
  intro c hc
  rw [toList_toString] at hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  exact (digit_facts
    (by rw [isDigit_eq]; exact hd)).2.1

theorem ascii_lim (lo : UInt64) (hi : Option UInt64) :
    ∀ c ∈ (limText lo hi).toList, c.toNat < 128 := by
  cases hi with
  | none =>
    exact asc_append (asc_append (by decide) (ascii_toString _)) (by decide)
  | some h =>
    exact asc_append (asc_append (asc_append (asc_append (by decide) (ascii_toString _))
      (by decide)) (ascii_toString _)) (by decide)

theorem ascii_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : ∀ c ∈ (memText x a lo hi).toList, c.toNat < 128 := by
  have ha : ∀ c ∈ (atName a).toList, c.toNat < 128 := by cases a <;> decide
  exact asc_append (asc_append (asc_append (asc_append (asc_append (asc_append (by decide)
    (identOk_ascii hx)) (by decide)) ha) (by decide)) (ascii_lim lo hi)) (by decide)

/-- **The field round-trip contract of the memory line.** -/
theorem fieldRT_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : FieldRT (memSeg x a lo hi) (memText x a lo hi) :=
  ⟨render_mem x a lo hi, ascii_mem x a lo hi hx, textSeg_mem x a lo hi hx, memSeg_ok x a lo hi⟩

/-- **A one-memory module, source side.** Production `Render.render` prints it, and production
`parseString` reads the text back to it, up to locations. -/
theorem parseString_render_mem (x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) :
    ∃ s p, Render.render [memTarget x a lo hi] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memTarget x a lo hi] :=
  FieldRoundTrip.parseString_render_fields [(memSeg x a lo hi, memText x a lo hi)]
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact fieldRT_mem x a lo hi hx)

/-! ## The production field -/

theorem memName_zero : Convert.memName 0 = "m_0" := by
  show "m_" ++ toString 0 = "m_0"
  apply String.ext
  rw [String.toList_append, toList_toString, Nat.toDigits_of_lt_base (by decide),
    show Nat.digitChar 0 = '0' from Nat.digitChar_eq_zero.mpr rfl]
  rfl

/-- Production `Convert.memField` writes `memPlainMod mt`'s memory as `memPlainTarget mt`. -/
theorem memField_memPlainMod (mt : Silmaril.Wasm.MemoryType) :
    Convert.memField (memPlainMod mt) 0 mt = memPlainTarget mt := by
  obtain ⟨a, ⟨lo, hi⟩⟩ := mt
  cases a <;>
  · simp only [Convert.memField, memName_zero, memPlainTarget,
      memTarget, waxAddr, Convert.exportAttrs, memPlainMod,
      List.filter_nil, List.map_nil]
    rfl

theorem identOk_m0 : IdentOk "m_0" ':' = true := by decide

/-- **`memPlainMod mt`'s field, source side**, for every memory type. -/
theorem parseString_render_memPlain (mt : Silmaril.Wasm.MemoryType) :
    ∃ s p, Render.render [memPlainTarget mt] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memPlainTarget mt] :=
  parseString_render_mem "m_0" _ _ _ identOk_m0

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain
