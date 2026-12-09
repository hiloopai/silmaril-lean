module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs

@[expose] public section

/-! # The production `lex` of the exported `i32` constant template

The template is `constPrefixText ++ literal ++ constSuffixText`, ASCII. Decoding gives scalar
offsets equal to indices (`decode_off`), so every location is `⟨a, b⟩`. The token stream is the
chain of production `Lex.step`s, each proved by a follower-specific lemma of `LexInt.Steps`
(longest-match competitors bounded there, the spelling-specific conditions by `decide` here),
and the literal's `INT` by `LexInt.step_int`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open DU

/-! ## Decoding ASCII: offsets are indices -/

theorem decode_off {b : ByteArray} {l : List Char}
    (hb : b.data.toList = l.map (fun c => c.toNat.toUInt8)) (ha : ascii l = true) :
    ∀ n i (acc : Array (Char × Nat)), l.length - i = n →
    ∃ d, decodeUtf8.go b i acc = .ok d ∧ d.toList = acc.toList ++ (l.drop i).zipIdx i
  | 0, i, acc, hn => by
    refine ⟨acc, ?_, by simp [List.drop_eq_nil_of_le (show l.length ≤ i by omega)]⟩
    have hsz : b.size = l.length := by
      show b.data.size = l.length
      rw [← Array.length_toList, hb, List.length_map]
    unfold decodeUtf8.go; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  | n + 1, i, acc, hn => by
    have hsz : b.size = l.length := by
      show b.data.size = l.length
      rw [← Array.length_toList, hb, List.length_map]
    have hi : i < b.size := by omega
    have hli : i < l.length := by omega
    have hget : (b.get i hi) = l[i].toNat.toUInt8 := by
      have : b.data.toList[i]'(by simp; omega) =
          (l.map (fun c => c.toNat.toUInt8))[i]'(by simp; omega) := by simp only [hb]
      simpa [ByteArray.get] using this
    have hlt : l[i].toNat < 128 := by
      simp only [ascii, List.all_eq_true] at ha; simpa using ha l[i] (List.getElem_mem hli)
    have hnat : (b.get i hi).toNat = l[i].toNat := by rw [hget]; simp; omega
    unfold decodeUtf8.go
    rw [dite_eq_left_of_eq_true (eq_true hi), hnat]
    have hw : Utf8.width l[i].toNat = some 1 := by simp [Utf8.width]; omega
    rw [hw]
    have hnext : Utf8.next b i 1 = some l[i].toNat := by
      simp only [Utf8.next]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      have : b.get! i = b.get i hi := by simp [ByteArray.get!, ByteArray.get, hi]
      rw [Nat.add_zero, this, hnat]
    simp only [hnext, ite_eq_left_of_eq_true _ _ (eq_true (show 0 < 1 by omega))]
    obtain ⟨d, hd, hdl⟩ :=
      decode_off hb ha n (i + 1) (acc.push (Char.ofNat l[i].toNat, i)) (by omega)
    refine ⟨d, hd, ?_⟩
    rw [hdl, Array.toList_push, List.append_assoc, Char.ofNat_toNat, List.singleton_append,
      List.drop_eq_getElem_cons hli, List.zipIdx_cons]

/-! ## One step of `Lex.run` -/

theorem run_tok {src : LexSource} {f i j : Nat} {acc : Array LToken} {lt : LToken}
    (hs : Lex.step src i = .ok (some lt, j)) (hne : lt.tok ≠ .eof) :
    Lex.run src (f + 1) i acc = Lex.run src f j (acc.push lt) := by
  have : (lt.tok == .eof) = false := by simpa using hne
  simp [Lex.run, hs, bind, Except.bind, this]

theorem run_skip {src : LexSource} {f i j : Nat} {acc : Array LToken}
    (hs : Lex.step src i = .ok (none, j)) :
    Lex.run src (f + 1) i acc = Lex.run src f j acc := by
  simp [Lex.run, hs, bind, Except.bind]

theorem run_eof {src : LexSource} {f i j : Nat} {acc : Array LToken} {lt : LToken}
    (hs : Lex.step src i = .ok (some lt, j)) (he : lt.tok = .eof) :
    Lex.run src (f + 1) i acc = .ok (acc.push lt) := by
  have : (lt.tok == .eof) = true := by simp [he]
  simp [Lex.run, hs, bind, Except.bind, this]

theorem bytes_run : ['r', 'u', 'n'].flatMap utf8Bytes = [114, 117, 110] := by
  with_unfolding_all decide

/-! ## Steps inside the fixed prefix -/

/-- The prefix scalars. -/
abbrev P : List Char := constPrefixText.toList

theorem P_length : P.length = 69 := by decide

theorem psplit (X : List Char) (i : Nat) (w : List Char) (c : Char)
    (hP : P.drop i = w ++ c :: P.drop (i + w.length + 1)) :
    P ++ X = P.take i ++ w ++ c :: (P.drop (i + w.length + 1) ++ X) := by
  conv_lhs => rw [← List.take_append_drop i P, hP]
  simp

section Prefix

variable {src : LexSource} {X : List Char} (hX : src.chars.toList = P ++ X)
include hX

theorem pfixed (i j : Nat) {s : String} {t : Token} {c0 c : Char} {rest : List Char}
    (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (hP : P.drop i = (c0 :: rest) ++ c :: P.drop (i + (c0 :: rest).length + 1))
    (hi : i ≤ 69) (hj : i + (c0 :: rest).length = j) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) :
    Lex.step src i = .ok (some ⟨t, src.loc i j⟩, j) := by
  have := step_fixed (src := src) hs hmem (by rw [hX]; exact psplit X i _ c hP) hp hbs hl hid
  rwa [List.length_take_of_le (by rw [P_length]; exact hi), hj] at this

theorem pident (i j : Nat) (x : String) {c0 c : Char} {rest : List Char}
    (hx : x.toList = c0 :: rest)
    (hP : P.drop i = (c0 :: rest) ++ c :: P.drop (i + (c0 :: rest).length + 1))
    (hi : i ≤ 69) (hj : i + (c0 :: rest).length = j) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false)
    (hascii : (c0 :: rest).all (·.toNat < 128) = true)
    (hns : x ∉ fixedTokens.map (·.1))
    (hl : NoLonger (c0 :: rest) c = true) :
    Lex.step src i = .ok (some ⟨.ident x, src.loc i j⟩, j) := by
  have hxs : String.ofList (c0 :: rest) = x := by rw [← hx, String.ofList_toList]
  have := step_ident' (src := src) (by rw [hX]; exact psplit X i _ c hP) hp hbs hs hr hc hascii
    (by rw [hxs]; exact hns) hl
  rwa [List.length_take_of_le (by rw [P_length]; exact hi), hj, hxs] at this

theorem pspace (i : Nat) {c : Char} (hP : P.drop i = [' '] ++ c :: P.drop (i + 2))
    (hi : i ≤ 69) (hc1 : c ≠ ' ') (hc2 : c ≠ '\t') :
    Lex.step src i = .ok (none, i + 1) := by
  have := step_spaces (src := src) (n := 1) (by decide) (by rw [hX]; exact psplit X i _ c hP)
    hc1 hc2
  rwa [List.length_take_of_le (by rw [P_length]; exact hi)] at this

theorem pnewline (i : Nat) {c : Char} (hP : P.drop i = ['\n'] ++ c :: P.drop (i + 2))
    (hi : i ≤ 69) : Lex.step src i = .ok (none, i + 1) := by
  have := step_newline (src := src) (pre := P.take i) (post := c :: (P.drop (i + 2) ++ X))
    (by rw [hX, psplit X i _ c hP]; simp)
  rwa [List.length_take_of_le (by rw [P_length]; exact hi)] at this

theorem pstring (i j : Nat) {d : Char} {ds : List Char} {bytes : List UInt8}
    (hP : P.drop i = ['"'] ++ (d :: ds) ++ '"' :: P.drop (i + (d :: ds).length + 2))
    (hi : i ≤ 69) (hj : i + (d :: ds).length + 2 = j)
    (hall : (d :: ds).all isStringChar = true) (hbytes : (d :: ds).flatMap utf8Bytes = bytes) :
    Lex.step src i = .ok (some ⟨.string bytes, src.loc i j⟩, j) := by
  have hsplit : src.chars.toList = P.take i ++ ['"'] ++ (d :: ds) ++ '"' ::
      (P.drop (i + (d :: ds).length + 2) ++ X) := by
    rw [hX]
    conv_lhs => rw [← List.take_append_drop i P, hP]
    simp
  have := step_string (src := src) hsplit hall
  rwa [List.length_take_of_le (by rw [P_length]; exact hi), hj, hbytes] at this

end Prefix

/-- The four spaces that end the prefix, before the literal's first scalar `x0`. -/
theorem pspaces4 {src : LexSource} {x0 : Char} {X' : List Char}
    (hX : src.chars.toList = P ++ x0 :: X') (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') :
    Lex.step src 65 = .ok (none, 69) := by
  have hsplit : src.chars.toList = P.take 65 ++ List.replicate 4 ' ' ++ x0 :: X' := by
    rw [hX]
    have : P = P.take 65 ++ List.replicate 4 ' ' := by decide
    conv_lhs => rw [this]
  have := step_spaces (src := src) (n := 4) (by decide) hsplit h1 h2
  rwa [List.length_take_of_le (by rw [P_length]; decide)] at this

/-- The 24 prefix tokens with `src.loc` locations, in the order `Lex.run` pushes them. -/
def prefixArrAt (src : LexSource) : Array LToken :=
  let a : Array LToken := #[]
  let a := a.push ⟨.type_, src.loc 0 4⟩
  let a := a.push ⟨.ident "t_0", src.loc 5 8⟩
  let a := a.push ⟨.equal, src.loc 9 10⟩
  let a := a.push ⟨.fn, src.loc 11 13⟩
  let a := a.push ⟨.lparen, src.loc 13 14⟩
  let a := a.push ⟨.rparen, src.loc 14 15⟩
  let a := a.push ⟨.arrow, src.loc 16 18⟩
  let a := a.push ⟨.ident "i32", src.loc 19 22⟩
  let a := a.push ⟨.semi, src.loc 22 23⟩
  let a := a.push ⟨.sharp, src.loc 24 25⟩
  let a := a.push ⟨.lbracket, src.loc 25 26⟩
  let a := a.push ⟨.ident "export", src.loc 26 32⟩
  let a := a.push ⟨.equal, src.loc 33 34⟩
  let a := a.push ⟨.string [114, 117, 110], src.loc 35 40⟩
  let a := a.push ⟨.rbracket, src.loc 40 41⟩
  let a := a.push ⟨.fn, src.loc 42 44⟩
  let a := a.push ⟨.ident "f_0", src.loc 45 48⟩
  let a := a.push ⟨.colon, src.loc 48 49⟩
  let a := a.push ⟨.ident "t_0", src.loc 50 53⟩
  let a := a.push ⟨.lparen, src.loc 53 54⟩
  let a := a.push ⟨.rparen, src.loc 54 55⟩
  let a := a.push ⟨.arrow, src.loc 56 58⟩
  let a := a.push ⟨.ident "i32", src.loc 59 62⟩
  let a := a.push ⟨.lbrace, src.loc 63 64⟩
  a

/-- **The prefix:** 40 production steps from index 0 reach index 69 with the 24 prefix tokens. -/
theorem run_prefix {src : LexSource} {x0 : Char} {X' : List Char}
    (hX : src.chars.toList = P ++ x0 :: X') (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') (f : Nat) :
    Lex.run src (f + 40) 0 #[] = Lex.run src f 69 (prefixArrAt src) := by
  rw [run_tok (pfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't') (rest := ['y', 'p', 'e'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 4 (c := 't') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pident hX 5 8 "t_0" (c0 := 't') (rest := ['_', '0']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 8 (c := '=') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pfixed hX 9 10 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 10 (c := 'f') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pfixed hX 11 13 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n'])
      (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 13 14 (s := "(") (t := .lparen) (c0 := '(') (rest := [])
      (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 14 15 (s := ")") (t := .rparen) (c0 := ')') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 15 (c := '-') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pfixed hX 16 18 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 18 (c := 'i') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pident hX 19 22 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ';')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 22 23 (s := ";") (t := .semi) (c0 := ';') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pnewline hX 23 (c := '#') (by decide) (by decide))]
  rw [run_tok (pfixed hX 24 25 (s := "#") (t := .sharp) (c0 := '#') (rest := [])
      (c := '[') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 25 26 (s := "[") (t := .lbracket) (c0 := '[') (rest := [])
      (c := 'e') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pident hX 26 32 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 32 (c := '=') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pfixed hX 33 34 (s := "=") (t := .equal) (c0 := '=') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 34 (c := '"') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pstring hX 35 40 (d := 'r') (ds := ['u', 'n']) (bytes := [114, 117, 110])
      (by decide) (by decide) (by decide) (by decide) bytes_run) (by simp)]
  rw [run_tok (pfixed hX 40 41 (s := "]") (t := .rbracket) (c0 := ']') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pnewline hX 41 (c := 'f') (by decide) (by decide))]
  rw [run_tok (pfixed hX 42 44 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 44 (c := 'f') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pident hX 45 48 "f_0" (c0 := 'f') (rest := ['_', '0']) (c := ':')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 48 49 (s := ":") (t := .colon) (c0 := ':') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 49 (c := 't') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pident hX 50 53 "t_0" (c0 := 't') (rest := ['_', '0']) (c := '(')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 53 54 (s := "(") (t := .lparen) (c0 := '(') (rest := [])
      (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_tok (pfixed hX 54 55 (s := ")") (t := .rparen) (c0 := ')') (rest := [])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 55 (c := '-') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pfixed hX 56 58 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 58 (c := 'i') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pident hX 59 62 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pspace hX 62 (c := '{') (by decide) (by decide) (by decide) (by decide))]
  rw [run_tok (pfixed hX 63 64 (s := "{") (t := .lbrace) (c0 := '{') (rest := [])
      (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by simp)]
  rw [run_skip (pnewline hX 64 (c := ' ') (by decide) (by decide))]
  rw [run_skip (pspaces4 hX h1 h2)]
  rfl

/-! ## The tail: optional `-`, the `INT`, `;`, `}` and end of input -/

/-- The suffix scalars. -/
abbrev S : List Char := constSuffixText.toList

theorem S_eq : S = [';', '\n', '}', '\n'] := by decide

/-- No fixed spelling has a digit as its second scalar. -/
theorem fixed_second_not_digit :
    fixedTokens.all (fun p => decide (p.1.toList.length ≤ 1) ||
      (p.1.toList[1]?).all (fun x => !isDigit x)) = true := by decide

theorem noLonger_digit {c0 d : Char} (hd : isDigit d = true) : NoLonger [c0] d = true := by
  unfold NoLonger
  rw [List.all_eq_true]
  intro p hp
  have h := List.all_eq_true.mp fixed_second_not_digit p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · exact .inl (by simpa using h)
  · right
    rw [Bool.not_eq_true']
    cases hpre : ([c0] ++ [d]).isPrefixOf p.1.toList with
    | false => rfl
    | true =>
      exfalso
      have hpf := List.isPrefixOf_iff_prefix.mp hpre
      obtain ⟨u, hu⟩ := hpf
      rw [← hu] at h
      simp [hd] at h

theorem identShort_minus (d : Char) : IdentShort ['-'] d = true := by
  simp [IdentShort, idStart, Identifier.asciiStart]

/-- The literal and suffix, from index `q`: `INT`, `;`, newline, `}`, newline, end of input. -/
theorem run_lit {src : LexSource} {pre ds : List Char} {q : Nat} (hq : pre.length = q)
    (hds : DecRun ds)
    (hX : src.chars.toList = pre ++ ds ++ S) (f : Nat) (acc : Array LToken) :
    Lex.run src (f + 6) q acc =
      .ok ((((acc.push ⟨.int (String.ofList ds), src.loc q (q + ds.length)⟩).push
        ⟨.semi, src.loc (q + ds.length) (q + ds.length + 1)⟩).push
        ⟨.rbrace, src.loc (q + ds.length + 2) (q + ds.length + 3)⟩).push
        ⟨.eof, src.loc (q + ds.length + 4) (q + ds.length + 4)⟩) := by
  subst hq
  have hX' : src.chars.toList = pre ++ ds ++ [';', '\n', '}', '\n'] := by rw [hX, S_eq]
  have s1 := step_int (src := src) (pre := pre) (post := ['\n', '}', '\n']) hds
    (by decide : IntStop ';') (by rw [hX'])
  have s2 : Lex.step src (pre.length + ds.length) =
      .ok (some ⟨.semi, src.loc (pre.length + ds.length) (pre.length + ds.length + 1)⟩,
        pre.length + ds.length + 1) := by
    have := step_fixed (src := src) (pre := pre ++ ds) (post := ['}', '\n']) (s := ";")
      (t := .semi) (c0 := ';') (rest := []) (c := '\n') (by decide) (by decide)
      (by rw [hX']; simp) (by decide) (by decide) (by decide) (by decide)
    simpa using this
  have s3 : Lex.step src (pre.length + ds.length + 1) = .ok (none, pre.length + ds.length + 2) := by
    have := step_newline (src := src) (pre := pre ++ ds ++ [';']) (post := ['}', '\n'])
      (by rw [hX']; simp)
    simpa [Nat.add_assoc] using this
  have s4 : Lex.step src (pre.length + ds.length + 2) =
      .ok (some ⟨.rbrace, src.loc (pre.length + ds.length + 2) (pre.length + ds.length + 3)⟩,
        pre.length + ds.length + 3) := by
    have := step_fixed (src := src) (pre := pre ++ ds ++ [';', '\n']) (post := []) (s := "}")
      (t := .rbrace) (c0 := '}') (rest := []) (c := '\n') (by decide) (by decide)
      (by rw [hX']; simp) (by decide) (by decide) (by decide) (by decide)
    simpa [Nat.add_assoc] using this
  have s5 : Lex.step src (pre.length + ds.length + 3) = .ok (none, pre.length + ds.length + 4) := by
    have := step_newline (src := src) (pre := pre ++ ds ++ [';', '\n', '}']) (post := [])
      (by rw [hX']; simp)
    simpa [Nat.add_assoc] using this
  have hsize : pre.length + ds.length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX']; simp; omega
  rw [run_tok s1 (by simp), run_tok s2 (by simp), run_skip s3, run_tok s4 (by simp),
    run_skip s5]
  exact run_eof (step_eof' hsize) rfl

theorem step_minus {src : LexSource} {d0 : Char} {X : List Char} (hd : isDigit d0 = true)
    (hX : src.chars.toList = P ++ ['-'] ++ d0 :: X) :
    Lex.step src 69 = .ok (some ⟨.minus, src.loc 69 70⟩, 70) := by
  have hbs : d0 ≠ '\\' := by rintro rfl; exact absurd hd (by decide)
  have := step_fixed (src := src) (pre := P) (post := X) (s := "-") (t := .minus) (c0 := '-')
    (rest := []) (c := d0) (by decide) (by decide) hX (by decide) (by simpa using hbs)
    (noLonger_digit hd) (identShort_minus d0)
  simpa [P_length] using this

theorem digit_ascii {d : Char} (hd : isDigit d = true) : d.toNat < 128 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
    UInt32.le_iff_toNat_le] at hd
  have h2 := hd.2
  have h9 : ('9' : Char).val.toNat = 57 := rfl
  rw [h9] at h2
  show d.val.toNat < 128
  omega


theorem prefixArrAt_eq {src : LexSource} (h : ∀ a b, a ≤ 69 → b ≤ 69 → src.loc a b = ⟨a, b⟩) :
    prefixArrAt src = constPrefixToks.toArray := by
  unfold prefixArrAt
  repeat rw [h _ _ (by decide) (by decide)]
  rfl

/-! ## The whole source -/

/-- The literal's scalars: an optional `-`, then the digits. -/
def litChars (neg : Bool) (ds : List Char) : List Char := (if neg then ['-'] else []) ++ ds

theorem lex_lit (neg : Bool) (n : Nat) :
    lex (String.ofList (P ++ litChars neg (toString n).toList ++ S)).toUTF8 =
      .ok (constToks neg (toString n)) := by
  have hds : DecRun (toString n).toList := decRun_toString n
  obtain ⟨d0, ds', hdd⟩ : ∃ d0 ds', (toString n).toList = d0 :: ds' := by
    cases h : (toString n).toList with
    | nil => exact absurd h hds.1
    | cons a b => exact ⟨a, b, rfl⟩
  have hd0 : isDigit d0 = true := hds.2 d0 (by rw [hdd]; simp)
  set ds := (toString n).toList with hdsdef
  set l := P ++ litChars neg ds ++ S with hl
  have ha : ascii l = true := by
    simp only [ascii, List.all_eq_true]
    intro c hc
    simp only [hl, litChars, List.mem_append] at hc
    rcases hc with (hc | hc | hc) | hc
    · exact List.all_eq_true.mp (show P.all (·.toNat < 128) = true by decide) c hc
    · split at hc
      · simp at hc; subst hc; decide
      · simp at hc
    · simpa using digit_ascii (hds.2 c hc)
    · exact List.all_eq_true.mp (show S.all (·.toNat < 128) = true by decide) c hc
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
  have hlen : l.length = 73 + (if neg then 1 else 0) + ds.length := by
    simp only [hl, litChars, List.length_append, P_length]
    split <;> simp [S_eq] <;> omega
  have hL : ds.length = (toString n).length := String.length_toList
  have hstr : String.ofList ds = toString n := String.ofList_toList
  simp only [lex, hdec, bind, Except.bind]
  show Lex.run src (d.size + 2) 0 #[] = _
  clear_value src
  cases neg with
  | false =>
    have hX1 : src.chars.toList = P ++ d0 :: (ds' ++ S) := by
      rw [hX, hl]; simp [litChars, hdd]
    have hX2 : src.chars.toList = P ++ ds ++ S := by rw [hX, hl]; simp [litChars]
    have hd0s : d0 ≠ ' ' ∧ d0 ≠ '\t' := by
      constructor <;> (rintro rfl; exact absurd hd0 (by decide))
    rw [show d.size + 2 = (ds.length + 29 + 6) + 40 by simp at hlen; omega,
      run_prefix hX1 hd0s.1 hd0s.2, run_lit (pre := P) P_length hds hX2]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen
    rw [prefixArrAt_eq (fun a b ha hb => hloc a b (by omega) (by omega)),
      hloc 69 (69 + ds.length) (by omega) (by omega),
      hloc (69 + ds.length) (69 + ds.length + 1) (by omega) (by omega),
      hloc (69 + ds.length + 2) (69 + ds.length + 3) (by omega) (by omega),
      hloc (69 + ds.length + 4) (69 + ds.length + 4) (by omega) (by omega), hstr, hL]
    rfl
  | true =>
    have hXp : src.chars.toList = P ++ '-' :: (ds ++ S) := by rw [hX, hl]; simp [litChars]
    have hXm : src.chars.toList = P ++ ['-'] ++ d0 :: (ds' ++ S) := by
      rw [hX, hl]; simp [litChars, hdd]
    have hX2 : src.chars.toList = (P ++ ['-']) ++ ds ++ S := by rw [hX, hl]; simp [litChars]
    simp only [↓reduceIte] at hlen
    rw [show d.size + 2 = ((ds.length + 29 + 6) + 1) + 40 by omega,
      run_prefix hXp (by decide) (by decide), run_tok (step_minus hd0 hXm) (by simp),
      run_lit (pre := P ++ ['-']) (q := 70) (by simp [P_length]) hds hX2]
    rw [prefixArrAt_eq (fun a b ha hb => hloc a b (by omega) (by omega)),
      hloc 69 70 (by omega) (by omega),
      hloc 70 (70 + ds.length) (by omega) (by omega),
      hloc (70 + ds.length) (70 + ds.length + 1) (by omega) (by omega),
      hloc (70 + ds.length + 2) (70 + ds.length + 3) (by omega) (by omega),
      hloc (70 + ds.length + 4) (70 + ds.length + 4) (by omega) (by omega), hstr, hL]
    rfl

open Silmaril.Wasm.Wax.Full.Decompile.Param in
theorem constText_eq (b : BitVec 32) :
    constText b = String.ofList
      (P ++ litChars (decide (b.toInt < 0)) (toString b.toInt.natAbs).toList ++ S) := by
  rw [← String.ofList_toList (s := constText b)]
  congr 1
  simp only [constText, litText, Decompile.Literal.intSpelling, String.toList_append, litChars]
  by_cases hneg : b.toInt < 0
  · have hn : (-b.toInt).toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, decide_true, hn, String.toList_append]
    rfl
  · have hn : b.toInt.toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, decide_false, Bool.false_eq_true, hn, List.nil_append]
    rfl

/-- **The production `lex` of the decompiler's template** for every `i32` constant. -/
theorem lex_constText (b : BitVec 32) :
    lex (Decompile.Param.constText b).toUTF8 =
      .ok (constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) := by
  rw [constText_eq]
  exact lex_lit _ _

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
