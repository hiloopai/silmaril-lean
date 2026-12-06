module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs

@[expose] public section

/-! # Proofs: lex the numeric-constant module

* `seg_numPrefix_i64`: the 40-step prefix segment of the `i64` module, ending before the literal.
  Its boundary only needs the literal's first scalar to be neither a space nor a tab.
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

/-! ## The prefix -/

/-- The `i64` module prefix: 40 steps over 69 scalars. -/
theorem seg_numPrefix_i64 {src : LexSource} {x0 : Char} {X : List Char}
    (hX : src.chars.toList = [] ++ (numPrefix "i64").toList ++ x0 :: X) (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') :
    RunSeg src 0 69 40 (numPrefixKinds "i64") := by
  have s := RunSeg.refl (src := src) (([] : List Char).length + 0)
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
  have s := RunSeg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 19 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ';') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 22 1 (s := ";") (t := .semi) (c0 := ';')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 23 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 1 (s := "#") (t := .sharp) (c0 := '#')
    (rest := []) (c := '[') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 25 1 (s := "[") (t := .lbracket) (c0 := '[')
    (rest := []) (c := 'e') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 26 6 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 32 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 33 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 34 1 (c := '"') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sstring hX 35 5 (d := 'r') (ds := ['u', 'n']) (bytes := [114, 117, 110])
    (by decide) (by decide) (by decide) (by decide) bytes_run) (by simp)
  have s := RunSeg.seq s (sfixed hX 40 1 (s := "]") (t := .rbracket) (c0 := ']')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 41 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 42 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 44 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 45 3 "f_0" (c0 := 'f') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 48 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 49 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 50 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 53 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := ')') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 54 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 55 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 56 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 58 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 59 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 62 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 63 1 (s := "{") (t := .lbrace) (c0 := '{')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 64 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces_end hX 65 4 rfl (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact s.congr (by simp) (by simp) (by simp)
    (by simp [numPrefixKinds]; with_unfolding_all decide)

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

theorem constI64Text_toList (b : BitVec 64) :
    (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")).toList =
      (numPrefix "i64").toList ++ leafText .i64 0 b ++ ";\n}\n".toList := by
  simp only [constModuleText, numPrefix, String.toList_append, intSpelling_toList, leafText]
  simp
  rfl

theorem constI64Text_ascii (b : BitVec 64) :
    ascii (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")).toList =
      true := by
  rw [constI64Text_toList]
  have hp := CTreeModule.asciiL_lit (l := (numPrefix "i64").toList) (by decide)
  have h := CTreeModule.asciiL_append (CTreeModule.asciiL_append hp
    (CTreeModule.leafText_ascii .i64 0 b))
    (CTreeModule.asciiL_lit (l := ";\n}\n".toList) (by decide))
  exact List.all_eq_true.mpr fun c hc => by simpa using h c hc

/-- **The lexer reads the rendered `i64` module** as `constModKinds "i64" (leafKinds .i64 0 b)`. -/
theorem lex_constI64Text (b : BitVec 64) :
    ∃ ts, lex (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")).toUTF8
      = .ok ts ∧ ts.toList.map (·.tok) = constModKinds "i64" (leafKinds .i64 0 b) := by
  have ha := constI64Text_ascii b
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [constI64Text_toList] at hX
  have hdsize :
      d.size = ((numPrefix "i64").toList ++ leafText .i64 0 b ++ ";\n}\n".toList).length := by
    rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2),
    (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")).toUTF8.size⟩ :
    LexSource) = src at hX ⊢
  have s1 := seg_numPrefix_i64 (src := src) (x0 := '(')
    (X := (signedChars b ++ " : i64)".toList) ++ ";\n}\n".toList) (by rw [hX]; simp [leafText]; rfl)
    (by decide) (by decide)
  have hpl : (numPrefix "i64").toList.length = 69 := by decide
  obtain ⟨n2, s2⟩ := Proofs.Wasm.Wax.Full.LexInt.Lit.seg_leaf .i64 0 b (src := src)
    (pre := (numPrefix "i64").toList) (post := "\n}\n".toList) (c := ';')
    (by rw [hX]; simp) ⟨.inr (.inr (.inr rfl)), fun e => absurd e (by decide)⟩
  have s3 := ManyConst.seg_D (src := src) (pre := (numPrefix "i64").toList ++ leafText .i64 0 b)
    (X := []) (by rw [hX]; simp [ManyConst.FD])
  have s := RunSeg.seq (RunSeg.seq s1 s2 hpl.symm) s3 (by simp)
  have hsize : ((numPrefix "i64").toList ++ leafText .i64 0 b).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp; omega
  have hcat : ((numPrefix "i64").toList ++ leafText .i64 0 b).length =
      (numPrefix "i64").toList.length + (leafText .i64 0 b).length := List.length_append
  have hle := s.1
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s hsize (d.size + 1 - (40 + n2 + 4))
  rw [show d.size + 2 = (d.size + 1 - (40 + n2 + 4)) + 1 + (40 + n2 + 4) by
    have ht : ";\n}\n".toList.length = 4 := by decide
    simp only [List.length_append] at hdsize; rw [hpl] at hcat; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts]
  simp [constModKinds]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule
