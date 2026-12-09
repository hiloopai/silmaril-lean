module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLex.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeRead

@[expose] public section

/-! # Proofs: production `lex` of a module of constant-tree functions with direct calls

This follows `LexInt.ManyConst`. Each fixed piece is a chain of the `RunSeg` step lemmas inside a
concrete segment: the two type lines (`seg_type_*`) and each function's signature through its
opening `{` and indentation (`seg_head_*`). The export attribute, the export name, `]`, `fn`
and the function name are `ManyConst`'s `seg_A`, `StringLit.step_stringLit`, `seg_B` and
`seg_name`. The body is #9129's `KTreeRead.seg_ktree` before `;`, and `;`, `}` and the newlines
are `ManyConst.seg_D`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLex

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg (sfixed sident sspaces snewline sspaces_end)

abbrev TYi32 : List Char := "type t_0 = fn(i32, i32) -> i32;\n".toList

theorem seg_type_i32 {src : LexSource} {pre X : List Char}
    (hX : src.chars.toList = pre ++ TYi32 ++ X) :
    ∃ n, RunSeg src pre.length (pre.length + 32) n
      [.type_, .ident "t_0", .equal, .fn, .lparen, .ident "i32", .comma, .ident "i32", .rparen,
        .arrow, .ident "i32", .semi] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't')
    (rest := ['y', 'p', 'e']) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 4 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 5 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 8 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 9 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 11 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 13 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := 'i') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 14 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 17 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 19 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 22 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 23 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 26 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 27 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ';') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 30 1 (s := ";") (t := .semi) (c0 := ';')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 31 (by decide) (by decide)) (by simp)
  exact ⟨_, s.congr (by simp) (by simp) rfl (by simp)⟩

abbrev HDi32 : List Char := ": t_0(x_0: i32, x_1: i32) -> i32 {\n    ".toList

theorem seg_head_i32 {src : LexSource} {pre X : List Char} {x0 : Char}
    (hX : src.chars.toList = pre ++ HDi32 ++ x0 :: X) (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') :
    ∃ n, RunSeg src pre.length (pre.length + 39) n
      [.colon, .ident "t_0", .lparen, .ident "x_0", .colon, .ident "i32", .comma, .ident "x_1",
        .colon, .ident "i32", .rparen, .arrow, .ident "i32", .lbrace] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX 0 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 1 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 2 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 5 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := 'x') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 6 3 "x_0" (c0 := 'x') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 9 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 11 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 14 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 15 1 (c := 'x') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 16 3 "x_1" (c0 := 'x') (rest := ['_', '1'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 19 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 20 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 21 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 25 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 26 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 28 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 29 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 32 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 33 1 (s := "{") (t := .lbrace) (c0 := '{')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 34 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces_end hX 35 4 rfl (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact ⟨_, s.congr (by simp) (by simp) rfl (by simp)⟩

abbrev TYi64 : List Char := "type t_1 = fn(i64, i64) -> i64;\n".toList

theorem seg_type_i64 {src : LexSource} {pre X : List Char}
    (hX : src.chars.toList = pre ++ TYi64 ++ X) :
    ∃ n, RunSeg src pre.length (pre.length + 32) n
      [.type_, .ident "t_1", .equal, .fn, .lparen, .ident "i64", .comma, .ident "i64", .rparen,
        .arrow, .ident "i64", .semi] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't')
    (rest := ['y', 'p', 'e']) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 4 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 5 3 "t_1" (c0 := 't') (rest := ['_', '1'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 8 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 9 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 11 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 13 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := 'i') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 14 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 17 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 19 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 22 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 23 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 26 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 27 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ';') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 30 1 (s := ";") (t := .semi) (c0 := ';')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 31 (by decide) (by decide)) (by simp)
  exact ⟨_, s.congr (by simp) (by simp) rfl (by simp)⟩

abbrev HDi64 : List Char := ": t_1(x_0: i64, x_1: i64) -> i64 {\n    ".toList

theorem seg_head_i64 {src : LexSource} {pre X : List Char} {x0 : Char}
    (hX : src.chars.toList = pre ++ HDi64 ++ x0 :: X) (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') :
    ∃ n, RunSeg src pre.length (pre.length + 39) n
      [.colon, .ident "t_1", .lparen, .ident "x_0", .colon, .ident "i64", .comma, .ident "x_1",
        .colon, .ident "i64", .rparen, .arrow, .ident "i64", .lbrace] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX 0 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 1 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 2 3 "t_1" (c0 := 't') (rest := ['_', '1'])
    (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 5 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := 'x') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 6 3 "x_0" (c0 := 'x') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 9 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 11 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 14 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 15 1 (c := 'x') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 16 3 "x_1" (c0 := 'x') (rest := ['_', '1'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 19 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 20 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 21 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 25 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 26 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 28 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 29 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 32 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 33 1 (s := "{") (t := .lbrace) (c0 := '{')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 34 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces_end hX 35 4 rfl (by decide) (by decide) (by decide) h1 h2)
    (by simp)
  exact ⟨_, s.congr (by simp) (by simp) rfl (by simp)⟩


/-! ## A function field -/

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst (FA FB FD seg_A seg_B seg_D seg_name
  funcName_toList)

theorem typeName_zero : Decompile.Convert.typeName 0 = "t_0" := by
  simp only [Decompile.Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem typeName_one : Decompile.Convert.typeName 1 = "t_1" := by
  simp only [Decompile.Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

/-- The token kinds of a signature through `{`. -/
def headKinds (t : Silmaril.Wasm.IntType) : List Token :=
  [.colon, .ident (Decompile.Convert.typeName (tyNum t)), .lparen, .ident "x_0", .colon,
    .ident (tyName t),
    .comma, .ident "x_1", .colon, .ident (tyName t), .rparen, .arrow, .ident (tyName t), .lbrace]

/-- The width-specific signature segment `: t_k(x_0: T, x_1: T) -> T {` plus its indentation,
and its lexer segment. -/
theorem head_facts (t : Silmaril.Wasm.IntType) :
    ∃ HD : List Char, HD.length = 39 ∧ HD.head? = some ':' ∧
      (∀ (i : Nat) (name : String) (c : KTree t), (kfieldText i ⟨t, c⟩ name).toList =
        FA ++ (Render.stringLit name.toUTF8.toList).toList ++ FB ++
          (Decompile.Convert.funcName i).toList ++ HD ++ c.text Render.pStmt ++ FD) ∧
      (∀ {src : LexSource} {pre X : List Char} {x0 : Char},
        src.chars.toList = pre ++ HD ++ x0 :: X → x0 ≠ ' ' → x0 ≠ '\t' →
        ∃ n, RunSeg src pre.length (pre.length + 39) n (headKinds t)) := by
  cases t
  · refine ⟨HDi32, by decide, by decide, fun i name c => ?_, fun hX h1 h2 => ?_⟩
    · simp [kfieldText, String.toList_append, FA, FB, FD, HDi32, tyNum, tyName, typeName_zero]
    · obtain ⟨n, s⟩ := seg_head_i32 hX h1 h2
      exact ⟨n, s.congr rfl rfl rfl (by simp [headKinds, tyNum, tyName, typeName_zero])⟩
  · refine ⟨HDi64, by decide, by decide, fun i name c => ?_, fun hX h1 h2 => ?_⟩
    · simp [kfieldText, String.toList_append, FA, FB, FD, HDi64, tyNum, tyName, typeName_one]
    · obtain ⟨n, s⟩ := seg_head_i64 hX h1 h2
      exact ⟨n, s.congr rfl rfl rfl (by simp [headKinds, tyNum, tyName, typeName_one])⟩

theorem kfieldKinds_eq (i : Nat) (t : Silmaril.Wasm.IntType) (c : KTree t) (name : String) :
    kfieldKinds i ⟨t, c⟩ name =
      [.sharp, .lbracket, .ident "export", .equal, .string name.toUTF8.toList, .rbracket, .fn,
        .ident (Decompile.Convert.funcName i)] ++ headKinds t ++ ktreeKinds Render.pStmt c ++
        [.semi, .rbrace] := by
  simp [kfieldKinds, headKinds]

/-- **One function field**, at any index, width, body and export name. -/
theorem seg_kfield {src : LexSource} {pre rest : List Char} (i : Nat) (name : String)
    (t : Silmaril.Wasm.IntType) (c : KTree t)
    (hX : src.chars.toList = pre ++ (kfieldText i ⟨t, c⟩ name).toList ++ rest) :
    ∃ n, RunSeg src pre.length (pre.length + (kfieldText i ⟨t, c⟩ name).length) n
      (kfieldKinds i ⟨t, c⟩ name) := by
  obtain ⟨HD, hHDl, hHDh, hft, hseg⟩ := head_facts t
  have hlen := congrArg List.length (hft i name c)
  rw [hft] at hX
  generalize hS : Render.stringLit name.toUTF8.toList = S at hX hlen
  generalize hN : Decompile.Convert.funcName i = N at hX hlen
  have hSl : S.toList = '"' :: StringLit.body name.toUTF8.toList ++ ['"'] := by
    rw [← hS]; exact Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_toList _
  have hNl : N.toList = 'f' :: '_' :: (toString i).toList := by rw [← hN]; exact funcName_toList i
  obtain ⟨x0, T', hTl, hx0⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.text_head c
    Render.pStmt
  have hx0' := Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.headK_ne hx0
  obtain ⟨HDt, hHDt⟩ : ∃ HDt, HD = ':' :: HDt := by
    cases HD with
    | nil => simp at hHDh
    | cons a l => simp at hHDh; exact ⟨l, by rw [hHDh]⟩
  have sA := seg_A (src := src) (pre := pre)
    (X := StringLit.body name.toUTF8.toList ++ '"' :: (FB ++ N.toList ++ HD ++
      c.text Render.pStmt ++ FD ++ rest)) (by rw [hX, hSl]; simp)
  have sS := RunSeg.tok (Proofs.Wasm.Wax.Full.LexInt.StringLit.step_stringLit (src := src)
    (pre := pre ++ FA) (post := FB ++ N.toList ++ HD ++ c.text Render.pStmt ++ FD ++ rest)
    name.toUTF8.toList (by rw [hX, hS]; simp))
    (by rw [Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_length]; omega)
    (by simp)
  have sB := seg_B (src := src) (pre := pre ++ FA ++ S.toList)
    (X := ('_' :: (toString i).toList) ++ HD ++ c.text Render.pStmt ++ FD ++ rest)
    (by rw [hX, hNl]; simp)
  have sN := seg_name (src := src) (pre := pre ++ FA ++ S.toList ++ FB)
    (X := HDt ++ c.text Render.pStmt ++ FD ++ rest) i (by rw [hX, hN, hHDt]; simp)
  obtain ⟨nH, sH⟩ := hseg (src := src) (pre := pre ++ FA ++ S.toList ++ FB ++ N.toList)
    (X := T' ++ FD ++ rest) (x0 := x0) (by rw [hX, hTl]; simp) hx0'.1 hx0'.2.1
  obtain ⟨nK, sK⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.seg_ktree c Render.pStmt
    (src := src) (pre := pre ++ FA ++ S.toList ++ FB ++ N.toList ++ HD)
    (post := FD.tail ++ rest) (ch := ';') (by rw [hX]; simp [FD])
    ⟨.inl (.inr (.inr (.inr rfl))), fun e => absurd e (by decide)⟩
  have sD := seg_D (src := src)
    (pre := pre ++ FA ++ S.toList ++ FB ++ N.toList ++ HD ++ c.text Render.pStmt)
    (X := rest) (by rw [hX]; simp)
  subst hS hN
  have hNlen : (Decompile.Convert.funcName i).length =
      (Decompile.Convert.funcName i).toList.length := String.length_toList.symm
  have t := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq sA sS
      (by simp [FA])) sB
    (by simp [FA, String.length_toList]; omega)) sN (by simp [FA, FB, String.length_toList]; omega))
    sH (by simp [FA, FB, String.length_toList]; omega))
    sK (by simp [FA, FB, String.length_toList, hHDl]; omega))
    sD (by simp [FA, FB, String.length_toList, hHDl]; omega)
  refine ⟨_, t.congr rfl ?_ rfl ?_⟩
  · rw [← String.length_toList, hlen]; simp [FA, FB, FD, String.length_toList, hHDl]; omega
  · rw [kfieldKinds_eq]; simp

/-! ## The whole module -/

/-- The fields of a list of indexed functions. -/
abbrev kfieldsText (L : List ((String × KFn) × Nat)) : String :=
  String.join (L.map fun (p, i) => kfieldText i p.2 p.1)

theorem seg_kfields {src : LexSource} : ∀ (L : List ((String × KFn) × Nat))
    (pre : List Char), src.chars.toList = pre ++ (kfieldsText L).toList →
    ∃ n, RunSeg src pre.length (pre.length + (kfieldsText L).length) n
      (L.flatMap fun (p, i) => kfieldKinds i p.2 p.1)
  | [], pre, _ => ⟨0, (RunSeg.refl _).congr rfl (by simp) rfl (by simp)⟩
  | (p, i) :: L, pre, hX => by
    have hj : kfieldsText ((p, i) :: L) = kfieldText i p.2 p.1 ++ kfieldsText L := by
      simp [kfieldsText, String.join_cons]
    rw [hj] at hX ⊢
    obtain ⟨n1, s1⟩ := seg_kfield (src := src) (pre := pre) (rest := (kfieldsText L).toList) i
      p.1 p.2.1 p.2.2 (by rw [hX]; simp)
    obtain ⟨n, s2⟩ := seg_kfields L (pre ++ (kfieldText i p.2 p.1).toList) (by rw [hX]; simp)
    refine ⟨_, (RunSeg.seq s1 s2 (by simp [String.length_toList])).congr rfl ?_ rfl (by simp)⟩
    simp [String.length_toList]; omega

theorem ktreesText_toList (fs : List (String × KFn)) :
    (ktreesText fs).toList = TYi32 ++ TYi64 ++ (kfieldsText fs.zipIdx).toList := by
  simp [ktreesText, kfieldsText, String.toList_append, TYi32, TYi64, ktypeText, tyNum, tyName,
    typeName_zero, typeName_one]

theorem kfield_ascii (i : Nat) (name : String) (t : Silmaril.Wasm.IntType) (c : KTree t) :
    ∀ ch ∈ (kfieldText i ⟨t, c⟩ name).toList, ch.toNat < 128 := by
  obtain ⟨HD, -, -, hft, -⟩ := head_facts t
  have hHD : ∀ ch ∈ HD, ch.toNat < 128 := by
    cases t
    · have h2 := hft 0 "" (.param 0)
      have : HD = HDi32 := by
        have hfi : (kfieldText 0 ⟨.i32, .param 0⟩ "").toList = FA ++
            (Render.stringLit "".toUTF8.toList).toList ++ FB ++
            (Decompile.Convert.funcName 0).toList ++ HDi32 ++
            (KTree.param 0 : KTree .i32).text Render.pStmt ++ FD := by
          simp [kfieldText, String.toList_append, FA, FB, FD, HDi32, tyNum, tyName, typeName_zero]
        rw [hfi] at h2
        simpa using h2.symm
      rw [this]; intro ch hch; simpa using List.all_eq_true.mp (show HDi32.all (·.toNat < 128) =
        true by decide) ch hch
    · have h2 := hft 0 "" (.param 0)
      have : HD = HDi64 := by
        have hfi : (kfieldText 0 ⟨.i64, .param 0⟩ "").toList = FA ++
            (Render.stringLit "".toUTF8.toList).toList ++ FB ++
            (Decompile.Convert.funcName 0).toList ++ HDi64 ++
            (KTree.param 0 : KTree .i64).text Render.pStmt ++ FD := by
          simp [kfieldText, String.toList_append, FA, FB, FD, HDi64, tyNum, tyName, typeName_one]
        rw [hfi] at h2
        simpa using h2.symm
      rw [this]; intro ch hch; simpa using List.all_eq_true.mp (show HDi64.all (·.toNat < 128) =
        true by decide) ch hch
  intro ch hch
  rw [hft, funcName_toList] at hch
  have hi := decRun_toString i
  have htext := Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRead.text_ascii c Render.pStmt
  simp only [List.mem_append, List.mem_cons] at hch
  rcases hch with (((((hch | hch) | hch) | hch | hch | hch) | hch) | hch) | hch
  · simpa using List.all_eq_true.mp (show FA.all (·.toNat < 128) = true by decide) ch hch
  · exact Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_ascii _ ch hch
  · simpa using List.all_eq_true.mp (show FB.all (·.toNat < 128) = true by decide) ch hch
  · subst hch; decide
  · subst hch; decide
  · exact digit_ascii (hi.2 ch hch)
  · exact hHD ch hch
  · exact htext ch hch
  · simpa using List.all_eq_true.mp (show FD.all (·.toNat < 128) = true by decide) ch hch

theorem ktreesText_ascii (fs : List (String × KFn)) :
    ∀ ch ∈ (ktreesText fs).toList, ch.toNat < 128 := by
  intro ch hch
  rw [ktreesText_toList] at hch
  rcases List.mem_append.mp hch with hch | hch
  · simpa using List.all_eq_true.mp (show (TYi32 ++ TYi64).all (·.toNat < 128) = true by decide)
      ch hch
  · simp only [kfieldsText, String.toList_join, List.mem_flatMap, List.mem_map] at hch
    obtain ⟨_, ⟨⟨p, i⟩, -, rfl⟩, hch⟩ := hch
    exact kfield_ascii i p.1 p.2.1 p.2.2 ch hch

/-- **Production `lex` of the module text**, for every list of functions and export names. -/
theorem lex_ktreesText (fs : List (String × KFn)) :
    ∃ ts, lex (ktreesText fs).toUTF8 = .ok ts ∧ ts.toList.map (·.tok) = ktreesKinds fs := by
  have ha : ascii (ktreesText fs).toList = true :=
    List.all_eq_true.mpr fun c hc => by simpa using ktreesText_ascii fs c hc
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  have hdsize : d.size = (ktreesText fs).toList.length := by
    rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (ktreesText fs).toUTF8.size⟩ : LexSource) =
    src at hX ⊢
  rw [ktreesText_toList] at hX hdsize
  obtain ⟨n1, sT1⟩ := seg_type_i32 (src := src) (pre := [])
    (X := TYi64 ++ (kfieldsText fs.zipIdx).toList) (by rw [hX]; simp)
  obtain ⟨n2, sT2⟩ := seg_type_i64 (src := src) (pre := TYi32)
    (X := (kfieldsText fs.zipIdx).toList) (by rw [hX])
  obtain ⟨n, sF⟩ := seg_kfields (src := src) fs.zipIdx (TYi32 ++ TYi64) (by rw [hX])
  have h32 : TYi32.length = 32 := by decide
  have h64 : TYi64.length = 32 := by decide
  have hseq := RunSeg.seq (RunSeg.seq sT1 sT2 (by simp [h32])) sF (by simp [h32, h64])
  simp only [List.length_nil, List.length_append, h32, h64] at hseq
  obtain ⟨hle, ts, hts, hrun⟩ := hseq
  have hcs : src.chars.size = 32 + 32 + (kfieldsText fs.zipIdx).toList.length := by
    rw [← Array.length_toList, hX, List.length_append, List.length_append, h32, h64]
  have hfl : (kfieldsText fs.zipIdx).toList.length = (kfieldsText fs.zipIdx).length :=
    String.length_toList
  rw [List.length_append, List.length_append, h32, h64] at hdsize
  rw [show d.size + 2 = ((d.size + 1 - (n1 + n2 + n)) + 1) + (n1 + n2 + n) by omega, hrun,
    run_eof (step_eof' (by omega)) rfl]
  refine ⟨_, rfl, ?_⟩
  simp [hts, ktreesKinds, ktypeKinds, tyNum, tyName, typeName_zero, typeName_one]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLex
