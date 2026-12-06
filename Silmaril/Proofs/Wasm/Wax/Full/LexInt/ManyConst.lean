module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StringLit
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyPrefix.Defs

@[expose] public section

/-! # Proofs: production `lex` of the list template `manyConstText fs`

`Seg src i j n ks` says that `n` production `Lex.run` steps from scalar `i` reach `j`, pushing
tokens of kinds `ks`, whatever the remaining fuel and accumulator. Segments compose
(`Seg.trans`), and every step consumes at least one scalar (`i + n ≤ j`), which bounds the fuel
that `lex` supplies.

The text is a type line and one field per function. Each fixed piece is stepped through with the
follower-specific lemmas of `LexInt.Steps`, at a position `pre.length + k` inside a concrete
segment `W`; the export name is `StringLit.step_stringLit`, the function name an identifier
`f_<digits>`, the literal an optional `-` then `LexInt.step_int`. Locations are not tracked:
`Task.lexManyConstText` constrains only token kinds.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU

/-! ## Segments of a run -/

/-- `n` run steps from `i` reach `j` and push tokens of kinds `ks`. -/
def Seg (src : LexSource) (i j n : Nat) (ks : List Token) : Prop :=
  i + n ≤ j ∧ ∃ ts : List LToken, ts.map (·.tok) = ks ∧
    ∀ f acc, Lex.run src (f + n) i acc = Lex.run src f j (acc ++ ts.toArray)

namespace Seg

variable {src : LexSource}

theorem refl (i : Nat) : Seg src i i 0 [] :=
  ⟨by omega, [], rfl, fun f acc => by simp⟩

theorem trans {i j k n m : Nat} {ks ks' : List Token} (h1 : Seg src i j n ks)
    (h2 : Seg src j k m ks') : Seg src i k (n + m) (ks ++ ks') := by
  obtain ⟨hl1, ts, hts, hr1⟩ := h1
  obtain ⟨hl2, ts', hts', hr2⟩ := h2
  refine ⟨by omega, ts ++ ts', by simp [hts, hts'], fun f acc => ?_⟩
  rw [show f + (n + m) = (f + m) + n by omega, hr1, hr2]
  simp [Array.append_assoc]

theorem tok {i j : Nat} {lt : LToken} (hs : Lex.step src i = .ok (some lt, j)) (hij : i < j)
    (hne : lt.tok ≠ .eof) : Seg src i j 1 [lt.tok] :=
  ⟨by omega, [lt], rfl, fun f acc => by rw [run_tok hs hne]; rfl⟩

theorem skip {i j : Nat} (hs : Lex.step src i = .ok (none, j)) (hij : i < j) :
    Seg src i j 1 [] :=
  ⟨by omega, [], rfl, fun f acc => by rw [run_skip hs]; simp⟩

theorem congr {i j n i' j' n' : Nat} {ks ks' : List Token} (h : Seg src i j n ks)
    (hi : i = i') (hj : j = j') (hn : n = n') (hk : ks = ks') : Seg src i' j' n' ks' := by
  subst hi hj hn hk; exact h

/-- `trans` with the meeting point's two spellings equated. -/
theorem seq {i j j' k n m : Nat} {ks ks' : List Token} (h1 : Seg src i j n ks)
    (h2 : Seg src j' k m ks') (e : j = j') : Seg src i k (n + m) (ks ++ ks') :=
  trans h1 (e ▸ h2)

end Seg

/-! ## Steps inside a concrete segment `W` at `pre.length + k` -/

theorem len_at {pre W : List Char} {k : Nat} (hk : k ≤ W.length) :
    (pre ++ W.take k).length = pre.length + k := by
  simp [List.length_take_of_le hk]

section InSeg

variable {src : LexSource} {pre W X : List Char} (hX : src.chars.toList = pre ++ W ++ X)
include hX

theorem split_at (k : Nat) (w : List Char) (c : Char)
    (hW : W.drop k = w ++ c :: W.drop (k + w.length + 1)) :
    src.chars.toList = (pre ++ W.take k) ++ w ++ c :: (W.drop (k + w.length + 1) ++ X) := by
  rw [hX]
  conv_lhs => rw [← List.take_append_drop k W, hW]
  simp

theorem sfixed (k len : Nat) {s : String} {t : Token} {c0 c : Char} {rest : List Char}
    (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (hW : W.drop k = (c0 :: rest) ++ c :: W.drop (k + (c0 :: rest).length + 1))
    (hk : k ≤ W.length) (hlen : (c0 :: rest).length = len) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) (hne : t ≠ .eof) :
    Seg src (pre.length + k) (pre.length + k + len) 1 [t] := by
  have := step_fixed (src := src) hs hmem (split_at hX k _ c hW) hp hbs hl hid
  rw [len_at hk, hlen] at this
  exact Seg.tok this (by subst hlen; simp) hne

theorem sident (k len : Nat) (x : String) {c0 c : Char} {rest : List Char}
    (hx : x.toList = c0 :: rest)
    (hW : W.drop k = (c0 :: rest) ++ c :: W.drop (k + (c0 :: rest).length + 1))
    (hk : k ≤ W.length) (hlen : (c0 :: rest).length = len) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false)
    (hascii : (c0 :: rest).all (·.toNat < 128) = true)
    (hns : x ∉ fixedTokens.map (·.1)) (hl : NoLonger (c0 :: rest) c = true) :
    Seg src (pre.length + k) (pre.length + k + len) 1 [.ident x] := by
  have hxs : String.ofList (c0 :: rest) = x := by rw [← hx, String.ofList_toList]
  have := step_ident' (src := src) (split_at hX k _ c hW) hp hbs hs hr hc hascii
    (by rw [hxs]; exact hns) hl
  rw [len_at hk, hlen, hxs] at this
  exact Seg.tok this (by subst hlen; simp) (by simp)

theorem sspaces (k n : Nat) {c : Char}
    (hW : W.drop k = List.replicate n ' ' ++ c :: W.drop (k + n + 1))
    (hk : k ≤ W.length) (hn : 0 < n) (hc1 : c ≠ ' ') (hc2 : c ≠ '\t') :
    Seg src (pre.length + k) (pre.length + k + n) 1 [] := by
  have := step_spaces (src := src) hn
    (split_at hX k _ c (by simpa using hW)) hc1 hc2
  rw [len_at hk] at this
  exact Seg.skip this (by omega)

theorem snewline (k : Nat) (hW : W.drop k = '\n' :: W.drop (k + 1)) (hk : k ≤ W.length) :
    Seg src (pre.length + k) (pre.length + k + 1) 1 [] := by
  have := step_newline (src := src) (pre := pre ++ W.take k) (post := W.drop (k + 1) ++ X)
    (by rw [hX]; conv_lhs => rw [← List.take_append_drop k W, hW]
        simp)
  rw [len_at hk] at this
  exact Seg.skip this (by omega)

/-- Trailing spaces of `W`, followed by the first scalar `c` of `X`. -/
theorem sspaces_end (k n : Nat) {c : Char} {X' : List Char} (hXc : X = c :: X')
    (hW : W.drop k = List.replicate n ' ') (hk : k ≤ W.length) (hn : 0 < n) (hc1 : c ≠ ' ')
    (hc2 : c ≠ '\t') : Seg src (pre.length + k) (pre.length + k + n) 1 [] := by
  have := step_spaces (src := src) (pre := pre ++ W.take k) (post := X') hn
    (by rw [hX, hXc]; conv_lhs => rw [← List.take_append_drop k W, hW]
        simp) hc1 hc2
  rw [len_at hk] at this
  exact Seg.skip this (by omega)

end InSeg

/-! ## The type line -/

/-- `type t_0 = fn() -> i32;` and its newline. -/
abbrev TL : List Char := "type t_0 = fn() -> i32;\n".toList

theorem seg_type {src : LexSource} {X : List Char} (hX : src.chars.toList = TL ++ X) :
    Seg src 0 24 15 typeKinds := by
  have hX : src.chars.toList = [] ++ TL ++ X := hX
  have s := Seg.refl (src := src) ([] : List Char).length
  have s := Seg.seq s (sfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't')
    (rest := ['y', 'p', 'e']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 4 1 (c := 't') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sident hX 5 3 "t_0" (c0 := 't') (rest := ['_', '0']) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 8 1 (c := '=') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 9 1 (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 10 1 (c := 'f') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 11 2 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n']) (c := '(')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 13 1 (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := ')')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 14 1 (s := ")") (t := .rparen) (c0 := ')') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 15 1 (c := '-') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 16 2 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sident hX 19 3 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ';')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 22 1 (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (snewline hX 23 (by decide) (by decide)) (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp [typeKinds])

/-! ## Pieces of a field -/

/-- `#[export = ` -/
abbrev FA : List Char := "#[export = ".toList
/-- `]`, newline, `fn ` -/
abbrev FB : List Char := "]\nfn ".toList
/-- `: t_0() -> i32 {`, newline, four spaces -/
abbrev FC : List Char := ": t_0() -> i32 {\n    ".toList
/-- `;`, newline, `}`, newline -/
abbrev FD : List Char := ";\n}\n".toList

theorem field_toList (i : Nat) (lit name : String) :
    (fnFieldText i lit name).toList = FA ++ (Render.stringLit name.toUTF8.toList).toList ++ FB ++
      (Decompile.Convert.funcName i).toList ++ FC ++ lit.toList ++ FD := by
  simp [fnFieldText, String.toList_append, FA, FB, FC, FD]

theorem funcName_toList (i : Nat) :
    (Decompile.Convert.funcName i).toList = 'f' :: '_' :: (toString i).toList := by
  simp [Decompile.Convert.funcName, String.toList_append]
  rfl

theorem no_f_underscore : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['f', '_'])) = true := by
  decide

theorem noLonger_fname (ds : List Char) (c : Char) : NoLonger ('f' :: '_' :: ds) c = true := by
  unfold NoLonger
  rw [List.all_eq_true]
  intro p hp
  have h := List.all_eq_true.mp no_f_underscore p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  right
  cases hpre : (('f' :: '_' :: ds) ++ [c]).isPrefixOf p.1.toList with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
    rw [← hu] at h
    simp at h

theorem fname_not_fixed {x : String} {ds : List Char} (hx : x.toList = 'f' :: '_' :: ds) :
    x ∉ fixedTokens.map (·.1) := by
  intro hmem
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hmem
  have h := List.all_eq_true.mp no_f_underscore p hp
  rw [hpx, hx] at h
  simp at h

theorem idCont_digit {d : Char} (hd : isDigit d = true) : idCont d = true := by
  simp only [isDigit, Bool.and_eq_true] at hd
  simp [idCont, Identifier.asciiCont, hd]

theorem seg_A {src : LexSource} {pre X : List Char}
    (hX : src.chars.toList = pre ++ (FA ++ ['"']) ++ X) :
    Seg src pre.length (pre.length + 11) 6 [.sharp, .lbracket, .ident "export", .equal] := by
  have s := Seg.refl (src := src) (pre.length + 0)
  have s := Seg.seq s (sfixed hX 0 1 (s := "#") (t := .sharp) (c0 := '#') (rest := []) (c := '[')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) rfl
  have s := Seg.seq s (sfixed hX 1 1 (s := "[") (t := .lbracket) (c0 := '[') (rest := [])
    (c := 'e') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sident hX 2 6 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 8 1 (c := '=') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 9 1 (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 10 1 (c := '"') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_B {src : LexSource} {pre X : List Char}
    (hX : src.chars.toList = pre ++ (FB ++ ['f']) ++ X) :
    Seg src pre.length (pre.length + 5) 4 [.rbracket, .fn] := by
  have s := Seg.refl (src := src) (pre.length + 0)
  have s := Seg.seq s (sfixed hX 0 1 (s := "]") (t := .rbracket) (c0 := ']') (rest := [])
    (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) rfl
  have s := Seg.seq s (snewline hX 1 (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 2 2 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 4 1 (c := 'f') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_C {src : LexSource} {pre X : List Char} {x0 : Char}
    (hX : src.chars.toList = pre ++ FC ++ x0 :: X) (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') :
    Seg src pre.length (pre.length + 21) 13
      [.colon, .ident "t_0", .lparen, .rparen, .arrow, .ident "i32", .lbrace] := by
  have s := Seg.refl (src := src) (pre.length + 0)
  have s := Seg.seq s (sfixed hX 0 1 (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) rfl
  have s := Seg.seq s (sspaces hX 1 1 (c := 't') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sident hX 2 3 "t_0" (c0 := 't') (rest := ['_', '0']) (c := '(')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 5 1 (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := ')')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 6 1 (s := ")") (t := .rparen) (c0 := ')') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 7 1 (c := '-') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 8 2 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 10 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sident hX 11 3 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces hX 14 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 15 1 (s := "{") (t := .lbrace) (c0 := '{') (rest := [])
    (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (snewline hX 16 (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sspaces_end hX 17 4 rfl (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_D {src : LexSource} {pre X : List Char} (hX : src.chars.toList = pre ++ FD ++ X) :
    Seg src pre.length (pre.length + 4) 4 [.semi, .rbrace] := by
  have s := Seg.refl (src := src) (pre.length + 0)
  have s := Seg.seq s (sfixed hX 0 1 (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) rfl
  have s := Seg.seq s (snewline hX 1 (by decide) (by decide)) (by simp)
  have s := Seg.seq s (sfixed hX 2 1 (s := "}") (t := .rbrace) (c0 := '}') (rest := [])
    (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := Seg.seq s (snewline hX 3 (by decide) (by decide)) (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_name {src : LexSource} {pre X : List Char} (i : Nat)
    (hX : src.chars.toList = pre ++ (Decompile.Convert.funcName i).toList ++ ':' :: X) :
    Seg src pre.length (pre.length + (Decompile.Convert.funcName i).length) 1
      [.ident (Decompile.Convert.funcName i)] := by
  have hds := decRun_toString i
  have hx := funcName_toList i
  rw [hx] at hX
  have := step_ident' (src := src) (c0 := 'f') (rest := '_' :: (toString i).toList) (c := ':') hX
    (by decide) (by simp) (by decide)
    (by
      simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true]
      exact ⟨by decide, fun d hd => idCont_digit (hds.2 d hd)⟩)
    (by decide)
    (by
      simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨by decide, by decide, fun d hd => digit_ascii (hds.2 d hd)⟩)
    (fname_not_fixed (x := String.ofList ('f' :: '_' :: (toString i).toList))
      (ds := (toString i).toList) (by simp only [String.toList_ofList]))
    (noLonger_fname _ _)
  have hxs : String.ofList ('f' :: '_' :: (toString i).toList) = Decompile.Convert.funcName i := by
    rw [← hx, String.ofList_toList]
  have hl : ('f' :: '_' :: (toString i).toList).length = (Decompile.Convert.funcName i).length := by
    rw [← hx, String.length_toList]
  rw [hxs, hl] at this
  exact Seg.tok this (by rw [← hl]; simp) (by simp)

theorem intSpelling_toList (b : BitVec 32) :
    (Decompile.Literal.intSpelling b).toList =
      (if b.toInt < 0 then ['-'] else []) ++ (toString b.toInt.natAbs).toList := by
  by_cases hneg : b.toInt < 0
  · have hn : (-b.toInt).toNat = b.toInt.natAbs := by omega
    simp only [Decompile.Literal.intSpelling, hneg, ↓reduceIte, hn, String.toList_append]
    rfl
  · have hn : b.toInt.toNat = b.toInt.natAbs := by omega
    simp only [Decompile.Literal.intSpelling, hneg, ↓reduceIte, hn, List.nil_append]

theorem seg_lit {src : LexSource} {pre X : List Char} (b : BitVec 32)
    (hX : src.chars.toList = pre ++ (Decompile.Literal.intSpelling b).toList ++ ';' :: X) :
    Seg src pre.length (pre.length + (Decompile.Literal.intSpelling b).length)
      (if b.toInt < 0 then 2 else 1)
      ((if b.toInt < 0 then [.minus] else []) ++ [.int (toString b.toInt.natAbs)]) := by
  have hsp := intSpelling_toList b
  have hlen : (Decompile.Literal.intSpelling b).length =
      (if b.toInt < 0 then 1 else 0) + (toString b.toInt.natAbs).toList.length := by
    rw [← String.length_toList, hsp]
    split
    · simp; omega
    · simp
  rw [hlen]
  rw [hsp] at hX
  have hds := decRun_toString b.toInt.natAbs
  generalize toString b.toInt.natAbs = sN at hX hds ⊢
  obtain ⟨d0, ds', hdd⟩ : ∃ d0 ds', sN.toList = d0 :: ds' := by
    cases h : sN.toList with
    | nil => exact absurd h hds.1
    | cons a l => exact ⟨a, l, rfl⟩
  have hd0 : isDigit d0 = true := hds.2 d0 (by rw [hdd]; simp)
  have hpos : 0 < sN.toList.length := by rw [hdd]; simp
  have s2 := fun (q : List Char) (hq : src.chars.toList = q ++ sN.toList ++ ';' :: X) =>
    step_int (src := src) (pre := q) (post := X) hds (by decide : IntStop ';') hq
  rw [String.ofList_toList] at s2
  by_cases hneg : b.toInt < 0
  · simp only [hneg, ↓reduceIte] at hX ⊢
    have hbs : d0 ≠ '\\' := by rintro rfl; exact absurd hd0 (by decide)
    have s1 := step_fixed (src := src) (pre := pre) (post := ds' ++ ';' :: X) (s := "-")
      (t := .minus) (c0 := '-') (rest := []) (c := d0) (by decide) (by decide)
      (by rw [hX, hdd]; simp) (by decide) (by simpa using hbs) (noLonger_digit hd0)
      (identShort_minus d0)
    have s2 := s2 (pre ++ ['-']) (by rw [hX]; simp)
    have t := Seg.seq (Seg.tok s1 (by simp) (by simp)) (Seg.tok s2 (by simp; omega) (by simp))
      (by simp)
    exact t.congr rfl (by simp; omega) rfl rfl
  · simp only [hneg, ↓reduceIte, List.nil_append] at hX ⊢
    have t := Seg.tok (s2 pre hX) (by omega) (by simp)
    exact t.congr rfl (by omega) rfl rfl

/-! ## One field -/

/-- **One function field**, followed by anything: `30` steps (`31` with a `-`) and its kinds. -/
theorem seg_field {src : LexSource} {pre rest : List Char} (i : Nat) (name : String)
    (b : BitVec 32)
    (hX : src.chars.toList =
      pre ++ (fnFieldText i (Decompile.Literal.intSpelling b) name).toList ++ rest) :
    Seg src pre.length
      (pre.length + (fnFieldText i (Decompile.Literal.intSpelling b) name).length)
      (30 + if b.toInt < 0 then 1 else 0) (fieldKinds i name b) := by
  rw [field_toList] at hX
  generalize hS : Render.stringLit name.toUTF8.toList = S at hX
  generalize hN : Decompile.Convert.funcName i = N at hX
  generalize hL : Decompile.Literal.intSpelling b = L at hX
  have hSl : S.toList = '"' :: StringLit.body name.toUTF8.toList ++ ['"'] := by
    rw [← hS]; exact Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_toList _
  have hNl : N.toList = 'f' :: '_' :: (toString i).toList := by rw [← hN]; exact funcName_toList i
  obtain ⟨x0, L', hLl, hx0⟩ :
      ∃ x0 L', L.toList = x0 :: L' ∧ x0 ≠ ' ' ∧ x0 ≠ '\t' := by
    rw [← hL, intSpelling_toList]
    have hds := decRun_toString b.toInt.natAbs
    cases h : (toString b.toInt.natAbs).toList with
    | nil => exact absurd h hds.1
    | cons d ds =>
      have hd : isDigit d = true := hds.2 d (by rw [h]; simp)
      split
      · exact ⟨'-', d :: ds, rfl, by decide, by decide⟩
      · refine ⟨d, ds, rfl, ?_, ?_⟩ <;> (rintro rfl; exact absurd hd (by decide))
  have sA := seg_A (src := src) (pre := pre)
    (X := StringLit.body name.toUTF8.toList ++ '"' :: (FB ++ N.toList ++ FC ++ L.toList ++ FD ++
      rest)) (by rw [hX, hSl]; simp)
  have sS := Seg.tok (Proofs.Wasm.Wax.Full.LexInt.StringLit.step_stringLit (src := src)
    (pre := pre ++ FA) (post := FB ++ N.toList ++ FC ++ L.toList ++ FD ++ rest)
    name.toUTF8.toList (by rw [hX, hS]; simp))
    (by rw [Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_length]; omega)
    (by simp)
  have sB := seg_B (src := src) (pre := pre ++ FA ++ S.toList)
    (X := ('_' :: (toString i).toList) ++ FC ++ L.toList ++ FD ++ rest)
    (by rw [hX, hNl]; simp)
  have sN := seg_name (src := src) (pre := pre ++ FA ++ S.toList ++ FB)
    (X := FC.tail ++ L.toList ++ FD ++ rest) i (by rw [hX, hN]; simp [FC])
  have sC := seg_C (src := src) (pre := pre ++ FA ++ S.toList ++ FB ++ N.toList)
    (X := L' ++ FD ++ rest) (x0 := x0) (by rw [hX, hLl]; simp) hx0.1 hx0.2
  have sL := seg_lit (src := src) (pre := pre ++ FA ++ S.toList ++ FB ++ N.toList ++ FC)
    (X := FD.tail ++ rest) b (by rw [hX, hL]; simp [FD])
  have sD := seg_D (src := src) (pre := pre ++ FA ++ S.toList ++ FB ++ N.toList ++ FC ++ L.toList)
    (X := rest) (by rw [hX]; simp)
  subst hS hN hL
  have t := Seg.seq (Seg.seq (Seg.seq (Seg.seq (Seg.seq (Seg.seq sA sS (by simp [FA])) sB
    (by simp [FA, String.length_toList]; omega)) sN (by simp [FA, FB, String.length_toList]; omega))
    sC (by simp [FA, FB, String.length_toList]; omega))
    sL (by simp [FA, FB, FC, String.length_toList]; omega))
    sD (by simp [FA, FB, FC, String.length_toList]; omega)
  refine t.congr rfl ?_ ?_ ?_
  · rw [← String.length_toList, field_toList]; simp [FA, FB, FC, FD, String.length_toList]; omega
  · split <;> simp
  · simp [fieldKinds]

/-! ## The whole template -/

/-- The fields of a list of indexed functions. -/
abbrev fieldsText (L : List ((String × BitVec 32) × Nat)) : String :=
  String.join (L.map fun (p, i) => fnFieldText i (Decompile.Literal.intSpelling p.2) p.1)

theorem seg_fields {src : LexSource} : ∀ (L : List ((String × BitVec 32) × Nat))
    (pre : List Char), src.chars.toList = pre ++ (fieldsText L).toList →
    ∃ n, Seg src pre.length (pre.length + (fieldsText L).length) n
      (L.flatMap fun (p, i) => fieldKinds i p.1 p.2)
  | [], pre, _ => ⟨0, (Seg.refl _).congr rfl (by simp) rfl (by simp)⟩
  | (p, i) :: L, pre, hX => by
    have hj : fieldsText ((p, i) :: L) =
        fnFieldText i (Decompile.Literal.intSpelling p.2) p.1 ++ fieldsText L := by
      simp [fieldsText, String.join_cons]
    rw [hj] at hX ⊢
    have s1 := seg_field (src := src) (pre := pre) (rest := (fieldsText L).toList) i p.1 p.2
      (by rw [hX]; simp)
    obtain ⟨n, s2⟩ := seg_fields L (pre ++ (fnFieldText i (Decompile.Literal.intSpelling p.2)
      p.1).toList) (by rw [hX]; simp)
    refine ⟨_, (Seg.seq s1 s2 (by simp [String.length_toList])).congr rfl ?_ rfl (by simp)⟩
    simp [String.length_toList]; omega

theorem manyConstText_toList (fs : List (String × BitVec 32)) :
    (manyConstText fs).toList = TL ++ (fieldsText fs.zipIdx).toList := by
  simp [manyConstText, fieldsText, String.toList_append, TL]

theorem field_ascii (i : Nat) (name : String) (b : BitVec 32) :
    ∀ c ∈ (fnFieldText i (Decompile.Literal.intSpelling b) name).toList, c.toNat < 128 := by
  intro c hc
  rw [field_toList, funcName_toList, intSpelling_toList] at hc
  have hi := decRun_toString i
  have hb := decRun_toString b.toInt.natAbs
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with (((((hc | hc) | hc) | hc | hc | hc) | hc) | hc | hc) | hc
  · simpa using List.all_eq_true.mp (show FA.all (·.toNat < 128) = true by decide) c hc
  · exact Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_ascii _ c hc
  · simpa using List.all_eq_true.mp (show FB.all (·.toNat < 128) = true by decide) c hc
  · subst hc; decide
  · subst hc; decide
  · exact digit_ascii (hi.2 c hc)
  · simpa using List.all_eq_true.mp (show FC.all (·.toNat < 128) = true by decide) c hc
  · split at hc
    · simp at hc; subst hc; decide
    · simp at hc
  · exact digit_ascii (hb.2 c hc)
  · simpa using List.all_eq_true.mp (show FD.all (·.toNat < 128) = true by decide) c hc

theorem manyConstText_ascii (fs : List (String × BitVec 32)) :
    ∀ c ∈ (manyConstText fs).toList, c.toNat < 128 := by
  intro c hc
  rw [manyConstText_toList] at hc
  rcases List.mem_append.mp hc with hc | hc
  · simpa using List.all_eq_true.mp (show TL.all (·.toNat < 128) = true by decide) c hc
  · simp only [fieldsText, String.toList_join, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨_, ⟨⟨p, i⟩, -, rfl⟩, hc⟩ := hc
    exact field_ascii i p.1 p.2 c hc

/-- **`Task.lexManyConstText fs`**, for every list of exported `i32` constants. -/
theorem lexManyConstText (fs : List (String × BitVec 32)) : Task.lexManyConstText fs := by
  have ha : ascii (manyConstText fs).toList = true :=
    List.all_eq_true.mpr fun c hc => by simpa using manyConstText_ascii fs c hc
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  have hdsize : d.size = (manyConstText fs).toList.length := by
    rw [← hX]; simp
  unfold Task.lexManyConstText
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (manyConstText fs).toUTF8.size⟩ : LexSource) =
    src at hX ⊢
  rw [manyConstText_toList] at hX hdsize
  have sT := seg_type (src := src) (X := (fieldsText fs.zipIdx).toList) hX
  obtain ⟨n, sF⟩ := seg_fields (src := src) fs.zipIdx TL hX
  have hTL : TL.length = 24 := by decide
  obtain ⟨hle, ts, hts, hrun⟩ := Seg.seq sT sF hTL.symm
  have hsize : TL.length + (fieldsText fs.zipIdx).length = src.chars.size := by
    rw [← Array.length_toList, hX]; simp [String.length_toList]
  rw [List.length_append] at hdsize
  have hfl : (fieldsText fs.zipIdx).toList.length = (fieldsText fs.zipIdx).length :=
    String.length_toList
  rw [show d.size + 2 = ((d.size + 1 - (15 + n)) + 1) + (15 + n) by omega, hrun,
    run_eof (step_eof' hsize) rfl]
  refine ⟨_, rfl, ?_⟩
  simp [hts, manyKinds]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst
