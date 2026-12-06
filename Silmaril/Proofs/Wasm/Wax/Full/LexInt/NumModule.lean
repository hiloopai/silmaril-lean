module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Float
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs

@[expose] public section

/-! # Proofs: lex the numeric-constant module

* `seg_numPrefix w`: the 40-step module prefix for any result-type name `w` that lexes as one
  identifier (`tyNameOk`, decided per name). It is one spine: three concrete text pieces
  (`seg_NP1`, `seg_NP2`, `seg_NP3`) and the name's identifier step twice (`seg_tyName`). Its
  boundary only needs the literal's first scalar to be neither a space nor a tab.
* `intSpelling_toList`: the decompiler's integer spelling is `LexInt.signedChars`, at every width.
* `lex_constI64Text`: production `lex` of the rendered `i64` module, for every bit pattern. The
  literal is `Lit.seg_leaf .i64` before `;`. Then come the `;` `}` tail (`ManyConst.seg_D`),
  `eof`, and the ASCII decoding bridge.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
  (sfixed sident sspaces snewline sspaces_end sstring)
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU

/-! ## The prefix, shared by every result-type name -/

/-- `type t_0 = fn() -> ` -/
abbrev NP1 : List Char := "type t_0 = fn() -> ".toList
/-- `;`, newline, `#[export = "run"]`, newline, `fn f_0: t_0() -> ` -/
abbrev NP2 : List Char := ";\n#[export = \"run\"]\nfn f_0: t_0() -> ".toList
/-- ` {`, newline, four spaces -/
abbrev NP3 : List Char := " {\n    ".toList

/-- A result-type name that lexes as one identifier before `;` and before a space. Checked by
`decide` for each name used (`i64`, `f32`, `f64`). -/
def tyNameOk (w : String) : Bool :=
  match w.toList with
  | c0 :: rest => PlainStart c0 && idStart c0 && rest.all idCont &&
      (c0 :: rest).all (fun c => decide (c.toNat < 128)) &&
      !((fixedTokens.map (·.1)).contains w) && NoLonger (c0 :: rest) ';' &&
      NoLonger (c0 :: rest) ' ' && (rest ++ [';']).head?.getD ';' != '\\' &&
      (rest ++ [' ']).head?.getD ' ' != '\\'
  | [] => false

theorem numPrefix_toList (w : String) :
    (numPrefix w).toList = NP1 ++ w.toList ++ NP2 ++ w.toList ++ NP3 := by
  simp [numPrefix, String.toList_append, NP1, NP2, NP3]

section Prefix

variable {src : LexSource} {pre X X' : List Char} {x0 : Char}

theorem seg_NP1 (hX : src.chars.toList = pre ++ NP1 ++ X) (hXc : X = x0 :: X') (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') :
    RunSeg src pre.length (pre.length + 19) 12
      [.type_, .ident "t_0", .equal, .fn, .lparen, .rparen, .arrow] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't')
    (rest := ['y', 'p', 'e']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 4 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 5 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 8 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 9 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 11 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := '(') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 13 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := ')') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 14 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 15 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 16 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces_end hX 18 1 hXc (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_NP2 (hX : src.chars.toList = pre ++ NP2 ++ X) (hXc : X = x0 :: X') (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') :
    RunSeg src pre.length (pre.length + 37) 22
      [.semi, .sharp, .lbracket, .ident "export", .equal, .string [114, 117, 110], .rbracket,
       .fn, .ident "f_0", .colon, .ident "t_0", .lparen, .rparen, .arrow] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX 0 1 (s := ";") (t := .semi) (c0 := ';')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 1 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 2 1 (s := "#") (t := .sharp) (c0 := '#')
    (rest := []) (c := '[') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 3 1 (s := "[") (t := .lbracket) (c0 := '[')
    (rest := []) (c := 'e') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 4 6 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 11 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 12 1 (c := '"') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sstring hX 13 5 (d := 'r') (ds := ['u', 'n']) (bytes := [114, 117, 110])
    (by decide) (by decide) (by decide) (by decide) bytes_run) (by simp)
  have s := RunSeg.seq s (sfixed hX 18 1 (s := "]") (t := .rbracket) (c0 := ']')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 19 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 20 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 22 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 23 3 "f_0" (c0 := 'f') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 26 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 27 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 28 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 31 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := ')') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 32 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 33 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 34 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces_end hX 36 1 hXc (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_NP3 (hX : src.chars.toList = pre ++ NP3 ++ X) (hXc : X = x0 :: X') (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') :
    RunSeg src pre.length (pre.length + 7) 4 [.lbrace] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sspaces hX 0 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 1 1 (s := "{") (t := .lbrace) (c0 := '{')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 2 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces_end hX 3 4 hXc (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

theorem seg_tyName (w : String) (hw : tyNameOk w = true) {post : List Char} {c : Char}
    (hc : c = ';' ∨ c = ' ') (h : src.chars.toList = pre ++ w.toList ++ c :: post) :
    RunSeg src pre.length (pre.length + w.length) 1 [.ident w] := by
  unfold tyNameOk at hw
  cases hwl : w.toList with
  | nil => rw [hwl] at hw; cases hw
  | cons c0 rest =>
    rw [hwl] at hw h
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hs⟩, hr⟩, ha⟩, hns⟩, hl1⟩, hl2⟩, hb1⟩, hb2⟩ :=
      hw
    have hws : String.ofList (c0 :: rest) = w := by rw [← hwl, String.ofList_toList]
    have hns' : String.ofList (c0 :: rest) ∉ fixedTokens.map (·.1) := by
      rw [hws]; intro hm; rw [List.contains_eq_any_beq] at hns
      simp only [List.any_eq_false, beq_iff_eq] at hns
      exact hns _ hm rfl
    have hlen : (c0 :: rest).length = w.length := by rw [← hwl, String.length_toList]
    rcases hc with rfl | rfl
    · have := step_ident' (src := src) h hp hb1 hs hr (by decide) ha hns' hl1
      rw [hws, hlen] at this
      exact RunSeg.tok this (by rw [← hlen]; simp) (by simp)
    · have := step_ident' (src := src) h hp hb2 hs hr (by decide) ha hns' hl2
      rw [hws, hlen] at this
      exact RunSeg.tok this (by rw [← hlen]; simp) (by simp)

theorem tyName_head (w : String) (hw : tyNameOk w = true) :
    ∃ c0 rest, w.toList = c0 :: rest ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' := by
  unfold tyNameOk at hw
  cases hwl : w.toList with
  | nil => rw [hwl] at hw; cases hw
  | cons c0 rest =>
    rw [hwl] at hw
    simp only [Bool.and_eq_true] at hw
    have hp := hw.1.1.1.1.1.1.1.1
    simp only [PlainStart, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    exact ⟨c0, rest, rfl, hp.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.2⟩

end Prefix

/-- **The module prefix** for any result-type name `w` that passes `tyNameOk`: 40 steps. -/
theorem seg_numPrefix (w : String) (hw : tyNameOk w = true) {src : LexSource} {x0 : Char}
    {X : List Char} (hX : src.chars.toList = [] ++ (numPrefix w).toList ++ x0 :: X)
    (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') :
    RunSeg src 0 (63 + 2 * w.length) 40 (numPrefixKinds w) := by
  rw [numPrefix_toList] at hX
  obtain ⟨c0, rest, hwl, hc1, hc2⟩ := tyName_head w hw
  have hwlen : w.toList.length = w.length := String.length_toList
  have s1 := seg_NP1 (src := src) (pre := []) (X := w.toList ++ NP2 ++ w.toList ++ NP3 ++ x0 :: X)
    (x0 := c0) (X' := rest ++ NP2 ++ w.toList ++ NP3 ++ x0 :: X) (by rw [hX]; simp)
    (by rw [hwl]; simp) hc1 hc2
  have s2 := seg_tyName (src := src) (pre := NP1) w hw (post := NP2.tail ++ w.toList ++ NP3 ++
    x0 :: X) (c := ';') (.inl rfl) (by rw [hX]; simp [NP2])
  have s3 := seg_NP2 (src := src) (pre := NP1 ++ w.toList) (X := w.toList ++ NP3 ++ x0 :: X)
    (x0 := c0) (X' := rest ++ NP3 ++ x0 :: X) (by rw [hX]; simp) (by rw [hwl]; simp) hc1 hc2
  have s4 := seg_tyName (src := src) (pre := NP1 ++ w.toList ++ NP2) w hw
    (post := NP3.tail ++ x0 :: X) (c := ' ') (.inr rfl) (by rw [hX]; simp [NP3])
  have s5 := seg_NP3 (src := src) (pre := NP1 ++ w.toList ++ NP2 ++ w.toList) (X := x0 :: X)
    (x0 := x0) (X' := X) (by rw [hX]; simp) rfl h1 h2
  have s := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp [NP1]))
    s3 (by simp [NP1, hwlen]; omega)) s4 (by simp [NP1, NP2, hwlen])) s5
    (by simp [NP1, NP2, hwlen]; omega)
  exact s.congr (by simp) (by simp [NP1, NP2, hwlen]; omega) (by simp)
    (by simp [numPrefixKinds]; with_unfolding_all decide)

/-! ## The whole module, for any literal with a lexer segment -/

/-- **The numeric-constant module** with result type `w` and literal text `lit`, given a run
segment for the literal before `;` (with any prefix and suffix), lexes as `constModKinds w litK`.
-/
theorem lex_numModule (w : String) (hw : tyNameOk w = true) (lit : List Char)
    (litK : List Token) (hhead : ∃ x0 r, lit = x0 :: r ∧ x0 ≠ ' ' ∧ x0 ≠ '\t')
    (hascii : ∀ c ∈ lit, c.toNat < 128)
    (hlit : ∀ (src : LexSource) (pre post : List Char),
      src.chars.toList = pre ++ lit ++ ';' :: post →
      ∃ n, RunSeg src pre.length (pre.length + lit.length) n litK) :
    ∃ ts, lex (String.ofList ((numPrefix w).toList ++ lit ++ ";\n}\n".toList)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = constModKinds w litK := by
  have htl4 : ";\n}\n".toList.length = 4 := by decide
  have htla : ";\n}\n".toList.all (·.toNat < 128) = true := by decide
  generalize htl : ";\n}\n".toList = tl at htl4 htla ⊢
  have ha : ascii (String.ofList ((numPrefix w).toList ++ lit ++ tl)).toList = true := by
    rw [String.toList_ofList]
    have hp : ∀ c ∈ (numPrefix w).toList, c.toNat < 128 := by
      rw [numPrefix_toList]
      unfold tyNameOk at hw
      have hwa : ∀ c ∈ w.toList, c.toNat < 128 := by
        cases hwl : w.toList with
        | nil => simp
        | cons c0 rest =>
          rw [hwl] at hw
          simp only [Bool.and_eq_true] at hw
          intro c hc
          simpa using List.all_eq_true.mp hw.1.1.1.1.1.2 c hc
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (((hc | hc) | hc) | hc) | hc
      · simpa using List.all_eq_true.mp (show NP1.all (·.toNat < 128) = true by decide) c hc
      · exact hwa c hc
      · simpa using List.all_eq_true.mp (show NP2.all (·.toNat < 128) = true by decide) c hc
      · exact hwa c hc
      · simpa using List.all_eq_true.mp (show NP3.all (·.toNat < 128) = true by decide) c hc
    refine List.all_eq_true.mpr fun c hc => ?_
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · simpa using hp c hc
    · simpa using hascii c hc
    · simpa using List.all_eq_true.mp htla c hc
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = ((numPrefix w).toList ++ lit ++ tl).length := by
    rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2),
    (String.ofList ((numPrefix w).toList ++ lit ++ tl)).toUTF8.size⟩ :
    LexSource) = src at hX ⊢
  obtain ⟨x0, r, hlr, hx1, hx2⟩ := hhead
  have s1 := seg_numPrefix w hw (src := src) (x0 := x0) (X := r ++ tl)
    (by rw [hX, hlr]; simp) hx1 hx2
  have hpl : (numPrefix w).toList.length = 63 + 2 * w.length := by
    rw [numPrefix_toList]; simp [NP1, NP2, NP3, String.length_toList]; omega
  obtain ⟨n2, s2⟩ := hlit src ((numPrefix w).toList) "\n}\n".toList (by rw [hX, ← htl]; simp)
  have s3 := ManyConst.seg_D (src := src) (pre := (numPrefix w).toList ++ lit) (X := [])
    (by rw [hX, ← htl]; simp [ManyConst.FD])
  have s := RunSeg.seq (RunSeg.seq s1 s2 hpl.symm) s3 (by simp)
  have hsize : ((numPrefix w).toList ++ lit).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp; omega
  have hcat : ((numPrefix w).toList ++ lit).length = (numPrefix w).toList.length + lit.length :=
    List.length_append
  have hle := s.1
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s hsize (d.size + 1 - (40 + n2 + 4))
  rw [show d.size + 2 = (d.size + 1 - (40 + n2 + 4)) + 1 + (40 + n2 + 4) by
    simp only [List.length_append] at hdsize; rw [hpl] at hcat; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts]
  simp [constModKinds]

theorem constModuleText_eq (w lit : String) :
    constModuleText w lit =
      String.ofList ((numPrefix w).toList ++ lit.toList ++ ";\n}\n".toList) := by
  rw [← String.toList_inj]
  simp [constModuleText, numPrefix, String.toList_append]

/-! ## The `i64` module -/

theorem intSpelling_toList {N : Nat} (b : BitVec N) :
    (Decompile.Literal.intSpelling b).toList = signedChars b := by
  unfold Decompile.Literal.intSpelling signedChars litNeg litDigits
  by_cases hneg : b.toInt < 0
  · have hn : (-b.toInt).toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, hn, String.toList_append, decide_true]
    rfl
  · have hn : b.toInt.toNat = b.toInt.natAbs := by omega
    simp only [hneg, ↓reduceIte, hn, decide_false, Bool.false_eq_true, List.nil_append]

/-- **The lexer reads the rendered `i64` module** as `constModKinds "i64" (leafKinds .i64 0 b)`. -/
theorem lex_constI64Text (b : BitVec 64) :
    ∃ ts, lex (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")).toUTF8
      = .ok ts ∧ ts.toList.map (·.tok) = constModKinds "i64" (leafKinds .i64 0 b) := by
  have hl : ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)").toList = leafText .i64 0 b := by
    simp only [String.toList_append, intSpelling_toList, leafText]
    simp
    rfl
  rw [constModuleText_eq, hl]
  exact lex_numModule "i64" (by decide) _ _ ⟨'(', _, rfl, by decide, by decide⟩
    (CTreeModule.leafText_ascii .i64 0 b)
    (fun src pre post h => Proofs.Wasm.Wax.Full.LexInt.Lit.seg_leaf .i64 0 b (src := src)
      (pre := pre) (post := post) (c := ';') h
      ⟨.inr (.inr (.inr rfl)), fun e => absurd e (by decide)⟩)

/-! ## The `f32` and `f64` modules -/

theorem signedText_toList (neg : Bool) (mag : String) :
    (signedText neg mag).toList = (if neg then ['-'] else []) ++ mag.toList := by
  cases neg <;> simp [signedText, String.toList_append]

theorem floatMag_ascii (e m bits : Nat) :
    ∀ c ∈ (Decompile.Convert.floatMagnitude e m bits).toList, c.toNat < 128 := by
  intro c hc
  have hhex : ∀ d, isHexDigit d = true → d.toNat < 128 := by
    intro d hd
    simp only [isHexDigit, isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Char.le_def, UInt32.le_iff_toNat_le] at hd
    show d.val.toNat < 128
    have h9 : ('9' : Char).val.toNat = 57 := rfl
    have hf : ('f' : Char).val.toNat = 102 := rfl
    have hF : ('F' : Char).val.toNat = 70 := rfl
    rcases hd with ((h | h) | h) <;> simp_all <;> omega
  rcases Float.floatMagnitude_shape e m bits with
    hm | ⟨hs, hhs, hm⟩ | ⟨H, F, E, sg, hsh, hm⟩
  · rw [hm] at hc; revert c; decide
  · rw [hm] at hc
    rcases List.mem_append.mp hc with hc | hc
    · have := List.all_eq_true.mp (show "nan:0x".toList.all (·.toNat < 128) = true by decide) c hc
      simpa using this
    · exact hhex c (hhs.2 c hc)
  · rw [hm] at hc
    simp only [hexText, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | ((hc | hc) | rfl | rfl | hc)
    · decide
    · decide
    · exact hhex c (hsh.head.2 c hc)
    · rcases hsh.frac with rfl | ⟨fr, rfl, hfr⟩
      · simp at hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact hhex c (hfr.2 c hc)
    · decide
    · rcases hsh.sign with rfl | rfl <;> decide
    · exact ConstLex.digit_ascii (hsh.exp.2 c hc)

theorem signedMag_head (neg : Bool) (e m bits : Nat) :
    ∃ d r, (if neg then ['-'] else []) ++ (Decompile.Convert.floatMagnitude e m bits).toList =
      d :: r ∧ (d = '-' ∨ d = 'i' ∨ d = 'n' ∨ d = '0') := by
  obtain ⟨d, r, hd, hdv⟩ := Float.floatMag_head e m bits
  cases neg
  · exact ⟨d, r, by simp [hd], by rcases hdv with rfl | rfl | rfl <;> simp⟩
  · exact ⟨'-', _, rfl, .inl rfl⟩

/-- **The rendered `f32` constant module** for every bit pattern, with the production sign and
magnitude. -/
theorem lex_constF32Text (b : BitVec 32) :
    ∃ ts, lex (constModuleText "f32"
        ("(" ++ signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ " : f32)")).toUTF8
      = .ok ts ∧ ts.toList.map (·.tok) =
        constModKinds "f32" (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) := by
  generalize hneg : floatNeg 8 23 b.toNat = neg
  have hmag : floatMag 8 23 b.toNat =
      Decompile.Convert.floatMagnitude 8 23 (b.toNat % 2 ^ (8 + 23)) := rfl
  rw [hmag]
  generalize b.toNat % 2 ^ (8 + 23) = bits
  rw [constModuleText_eq]
  have hl : ("(" ++ signedText neg (Decompile.Convert.floatMagnitude 8 23 bits) ++ " : f32)").toList
      = '(' :: (((if neg then ['-'] else []) ++ (Decompile.Convert.floatMagnitude 8 23 bits).toList)
        ++ " : f32)".toList) := by
    simp [String.toList_append, signedText_toList]
  rw [hl]
  obtain ⟨d, r, hd, hdv⟩ := signedMag_head neg 8 23 bits
  refine lex_numModule "f32" (by decide) _ _ ⟨'(', _, rfl, by decide, by decide⟩ ?_ ?_
  · intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | (hc | hc) | hc
    · decide
    · cases neg <;> simp at hc; subst hc; decide
    · exact floatMag_ascii 8 23 bits c hc
    · revert c hc; decide
  · intro src pre post h
    have hS : src.chars.toList = pre ++ ['('] ++ d :: (r ++ " : f32)".toList ++ ';' :: post) := by
      have hd' : ∀ X, (if neg then ['-'] else []) ++
          ((Decompile.Convert.floatMagnitude 8 23 bits).toList ++ X) = d :: (r ++ X) :=
        fun X => by rw [← List.append_assoc, hd]; rfl
      rw [h]; simp only [List.cons_append, List.append_assoc]; rw [hd']; simp
    have s1 : RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
      have hbs : d ≠ '\\' := by rcases hdv with rfl | rfl | rfl | rfl <;> decide
      exact OpTree.seg_fixed (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := d)
        (by decide) (by decide) hS (by decide) (by simpa using hbs)
        (by rcases hdv with rfl | rfl | rfl | rfl <;> decide) (Lit.identShort_paren d) (by simp)
    have s2 := Float.seg_floatLit neg 8 23 bits (src := src) (pre := pre ++ ['('])
      (post := ":".toList ++ " f32)".toList ++ ';' :: post) (c := ' ') (by rw [h]; simp)
      (by decide)
    have hW : src.chars.toList = (pre ++ ['('] ++ ((if neg then ['-'] else []) ++
        (Decompile.Convert.floatMagnitude 8 23 bits).toList)) ++ " : f32)".toList ++
        ';' :: post := by rw [h]; simp
    have t1 := RunSeg.sspaces hW 0 1 (c := ':') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t2 := RunSeg.sfixed hW 1 1 (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have t3 := RunSeg.sspaces hW 2 1 (c := 'f') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t4 := RunSeg.sident hW 3 3 "f32" (c0 := 'f') (rest := ['3', '2']) (c := ')')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := OpTree.seg_rparen (src := src) (pre := pre ++ ['('] ++ ((if neg then ['-'] else [])
      ++ (Decompile.Convert.floatMagnitude 8 23 bits).toList) ++ " : f32".toList) (post := post)
      (c := ';') (by rw [h]; simp) (.inr (.inr (.inr rfl)))
    exact ⟨_, (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq s1 s2 (by simp)) t1 (by simp; omega)) t2
      (by simp)) t3 (by simp)) t4 (by simp)) s3 (by simp; omega)).congr rfl (by simp; omega) rfl
      (by simp [f32LitKinds, floatSignedKinds])⟩

/-- **The rendered `f64` constant module** for every bit pattern, with the production sign and
magnitude. -/
theorem lex_constF64Text (b : BitVec 64) :
    ∃ ts, lex (constModuleText "f64"
        (signedText (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) =
        constModKinds "f64"
          (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)) := by
  generalize floatNeg 11 52 b.toNat = neg
  have hmag : floatMag 11 52 b.toNat =
      Decompile.Convert.floatMagnitude 11 52 (b.toNat % 2 ^ (11 + 52)) := rfl
  rw [hmag]
  generalize b.toNat % 2 ^ (11 + 52) = bits
  rw [constModuleText_eq, signedText_toList]
  obtain ⟨d, r, hd, hdv⟩ := signedMag_head neg 11 52 bits
  refine lex_numModule "f64" (by decide) _ _
    ⟨d, r, hd, by rcases hdv with rfl | rfl | rfl | rfl <;> decide,
      by rcases hdv with rfl | rfl | rfl | rfl <;> decide⟩ ?_ ?_
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · cases neg <;> simp at hc; subst hc; decide
    · exact floatMag_ascii 11 52 bits c hc
  · intro src pre post h
    exact ⟨_, (Float.seg_floatLit neg 11 52 bits (src := src) (pre := pre) (post := post)
      (c := ';') h (by decide)).congr rfl rfl rfl (by simp [floatSignedKinds])⟩

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule
