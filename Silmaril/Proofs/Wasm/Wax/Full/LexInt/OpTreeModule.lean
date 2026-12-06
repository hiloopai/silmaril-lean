module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: render and lex the whole operator-tree module

* `render_treeAst`: the production renderer prints `treeAst t e` as `treeText t e`. The body is
  `render_opTree` at the statement level, where it needs no parentheses (`opText_stmt`) and
  does not start with a block (`startsWithBlock_wax`).
* `lex_treeText`: production `lex` reads `treeText t e` as `treeKinds t e`. The run is the
  prefix segment (54 steps, one chain per integer type), `seg_opTree` for the body before `;`,
  the `;`, `}` tail (`ManyConst.seg_D`), and `eof` (`RunSeg.finish`). The text is ASCII, and
  every step consumes a scalar, so the fuel `lex` supplies is enough.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
  (sfixed sident sspaces snewline sspaces_end sstring)
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU

/-- The token kinds of `modPrefix t`. -/
def prefixKinds (t : Silmaril.Wasm.IntType) : List Token :=
  match t with
  | .i32 =>
    [.type_, .ident "t_0", .equal, .fn, .lparen, .ident "i32", .comma, .ident "i32", .rparen,
     .arrow, .ident "i32", .semi, .sharp, .lbracket, .ident "export", .equal, .string [114, 117,
     110], .rbracket, .fn, .ident "f_0", .colon, .ident "t_0", .lparen, .ident "x_0", .colon,
     .ident "i32", .comma, .ident "x_1", .colon, .ident "i32", .rparen, .arrow, .ident "i32",
     .lbrace]
  | .i64 =>
    [.type_, .ident "t_0", .equal, .fn, .lparen, .ident "i64", .comma, .ident "i64", .rparen,
     .arrow, .ident "i64", .semi, .sharp, .lbracket, .ident "export", .equal, .string [114, 117,
     110], .rbracket, .fn, .ident "f_0", .colon, .ident "t_0", .lparen, .ident "x_0", .colon,
     .ident "i64", .comma, .ident "x_1", .colon, .ident "i64", .rparen, .arrow, .ident "i64",
     .lbrace]

/-! ## The prefix -/

/-- The two-parameter header through its opening `{`. -/
def headBrace : Silmaril.Wasm.IntType → List Char
  | .i32 => ("type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\n" ++
      "fn f_0: t_0(x_0: i32, x_1: i32) -> i32 {").toList
  | .i64 => ("type t_0 = fn(i64, i64) -> i64;\n#[export = \"run\"]\n" ++
      "fn f_0: t_0(x_0: i64, x_1: i64) -> i64 {").toList


/-- **The two-parameter header through `{`**, before `c`, which is the newline of a body
or the `}` of an empty one. Shared by `seg_prefix_i32` and the empty-body lexer. -/
theorem seg_headBrace_i32 {src : LexSource} {pre X : List Char} {c : Char}
    (hX : src.chars.toList = pre ++ headBrace .i32 ++ c :: X) (hc : c = '\n' ∨ c = '}') :
    RunSeg src pre.length (pre.length + 90) 52 (prefixKinds .i32) := by
  have hX' : src.chars.toList = pre ++ headBrace .i32 ++ (c :: X) := hX
  replace hX := hX'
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
    (rest := []) (c := 'i') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 14 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 17 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 19 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 22 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 23 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 26 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 27 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ';') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 30 1 (s := ";") (t := .semi) (c0 := ';')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 31 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 32 1 (s := "#") (t := .sharp) (c0 := '#')
    (rest := []) (c := '[') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 33 1 (s := "[") (t := .lbracket) (c0 := '[')
    (rest := []) (c := 'e') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 34 6 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 40 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 41 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 42 1 (c := '"') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sstring hX 43 5 (d := 'r') (ds := ['u', 'n']) (bytes := [114, 117, 110])
    (by decide) (by decide) (by decide) (by decide) bytes_run) (by simp)
  have s := RunSeg.seq s (sfixed hX 48 1 (s := "]") (t := .rbracket) (c0 := ']')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 49 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 50 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 52 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 53 3 "f_0" (c0 := 'f') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 56 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 57 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 58 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 61 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := 'x') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 62 3 "x_0" (c0 := 'x') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 65 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 66 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 67 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 70 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 71 1 (c := 'x') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 72 3 "x_1" (c0 := 'x') (rest := ['_', '1'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 75 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 76 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 77 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 80 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 81 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 82 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 84 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 85 3 "i32" (c0 := 'i') (rest := ['3', '2'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 88 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have hl : src.chars.toList = (pre ++ (headBrace .i32).take 89) ++ ['{'] ++ c :: X := by
    rw [hX]; simp [headBrace]
  have hlen : ((headBrace .i32).take 89).length = 89 := by decide
  have sb : RunSeg src (pre.length + 89) (pre.length + 89 + 1) 1 [.lbrace] := by
    rcases hc with rfl | rfl <;>
    exact (Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_fixed (s := "{") (t := .lbrace)
      (c0 := '{') (rest := []) (by decide) (by decide) hl (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr (by simp [hlen]) (by simp [hlen]) rfl rfl
  have s := RunSeg.seq s sb (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp [prefixKinds])

theorem seg_prefix_i32 {src : LexSource} {x0 : Char} {X : List Char}
    (hX : src.chars.toList = [] ++ (modPrefix .i32).toList ++ x0 :: X) (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') :
    RunSeg src 0 95 54 (prefixKinds .i32) := by
  have hm : (modPrefix .i32).toList = headBrace .i32 ++ ['\n', ' ', ' ', ' ', ' '] := by decide
  have s1 := seg_headBrace_i32 (src := src) (pre := []) (c := '\n')
    (X := ' ' :: ' ' :: ' ' :: ' ' :: x0 :: X) (by rw [hX, hm]; simp) (.inl rfl)
  have s2 : RunSeg src 90 91 1 [] := RunSeg.skip (step_newline (pre := headBrace .i32)
    (post := ' ' :: ' ' :: ' ' :: ' ' :: x0 :: X) (by rw [hX, hm]; simp)) (by omega)
  have s3 : RunSeg src 91 95 1 [] := RunSeg.skip (step_spaces (pre := headBrace .i32 ++ ['\n'])
    (n := 4) (c := x0) (post := X) (by decide) (by rw [hX, hm]; simp [List.replicate]) h1 h2)
    (by omega)
  exact (RunSeg.seq (RunSeg.seq s1 s2 rfl) s3 rfl).congr rfl rfl rfl (by simp)

/-- **The two-parameter header through `{`**, before `c`, which is the newline of a body
or the `}` of an empty one. Shared by `seg_prefix_i64` and the empty-body lexer. -/
theorem seg_headBrace_i64 {src : LexSource} {pre X : List Char} {c : Char}
    (hX : src.chars.toList = pre ++ headBrace .i64 ++ c :: X) (hc : c = '\n' ∨ c = '}') :
    RunSeg src pre.length (pre.length + 90) 52 (prefixKinds .i64) := by
  have hX' : src.chars.toList = pre ++ headBrace .i64 ++ (c :: X) := hX
  replace hX := hX'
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
    (rest := []) (c := 'i') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 14 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 17 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 19 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 22 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 23 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 24 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 26 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 27 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ';') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 30 1 (s := ";") (t := .semi) (c0 := ';')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 31 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 32 1 (s := "#") (t := .sharp) (c0 := '#')
    (rest := []) (c := '[') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 33 1 (s := "[") (t := .lbracket) (c0 := '[')
    (rest := []) (c := 'e') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 34 6 "export" (c0 := 'e') (rest := ['x', 'p', 'o', 'r', 't'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 40 1 (c := '=') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 41 1 (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 42 1 (c := '"') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sstring hX 43 5 (d := 'r') (ds := ['u', 'n']) (bytes := [114, 117, 110])
    (by decide) (by decide) (by decide) (by decide) bytes_run) (by simp)
  have s := RunSeg.seq s (sfixed hX 48 1 (s := "]") (t := .rbracket) (c0 := ']')
    (rest := []) (c := '\n') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 49 (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 50 2 (s := "fn") (t := .fn) (c0 := 'f')
    (rest := ['n']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 52 1 (c := 'f') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 53 3 "f_0" (c0 := 'f') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 56 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 57 1 (c := 't') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 58 3 "t_0" (c0 := 't') (rest := ['_', '0'])
    (c := '(') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 61 1 (s := "(") (t := .lparen) (c0 := '(')
    (rest := []) (c := 'x') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 62 3 "x_0" (c0 := 'x') (rest := ['_', '0'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 65 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 66 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 67 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ',') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 70 1 (s := ",") (t := .comma) (c0 := ',')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 71 1 (c := 'x') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 72 3 "x_1" (c0 := 'x') (rest := ['_', '1'])
    (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 75 1 (s := ":") (t := .colon) (c0 := ':')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 76 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 77 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ')') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 80 1 (s := ")") (t := .rparen) (c0 := ')')
    (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 81 1 (c := '-') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 82 2 (s := "->") (t := .arrow) (c0 := '-')
    (rest := ['>']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 84 1 (c := 'i') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 85 3 "i64" (c0 := 'i') (rest := ['6', '4'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 88 1 (c := '{') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have hl : src.chars.toList = (pre ++ (headBrace .i64).take 89) ++ ['{'] ++ c :: X := by
    rw [hX]; simp [headBrace]
  have hlen : ((headBrace .i64).take 89).length = 89 := by decide
  have sb : RunSeg src (pre.length + 89) (pre.length + 89 + 1) 1 [.lbrace] := by
    rcases hc with rfl | rfl <;>
    exact (Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_fixed (s := "{") (t := .lbrace)
      (c0 := '{') (rest := []) (by decide) (by decide) hl (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr (by simp [hlen]) (by simp [hlen]) rfl rfl
  have s := RunSeg.seq s sb (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp [prefixKinds])

theorem seg_prefix_i64 {src : LexSource} {x0 : Char} {X : List Char}
    (hX : src.chars.toList = [] ++ (modPrefix .i64).toList ++ x0 :: X) (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') :
    RunSeg src 0 95 54 (prefixKinds .i64) := by
  have hm : (modPrefix .i64).toList = headBrace .i64 ++ ['\n', ' ', ' ', ' ', ' '] := by decide
  have s1 := seg_headBrace_i64 (src := src) (pre := []) (c := '\n')
    (X := ' ' :: ' ' :: ' ' :: ' ' :: x0 :: X) (by rw [hX, hm]; simp) (.inl rfl)
  have s2 : RunSeg src 90 91 1 [] := RunSeg.skip (step_newline (pre := headBrace .i64)
    (post := ' ' :: ' ' :: ' ' :: ' ' :: x0 :: X) (by rw [hX, hm]; simp)) (by omega)
  have s3 : RunSeg src 91 95 1 [] := RunSeg.skip (step_spaces (pre := headBrace .i64 ++ ['\n'])
    (n := 4) (c := x0) (post := X) (by decide) (by rw [hX, hm]; simp [List.replicate]) h1 h2)
    (by omega)
  exact (RunSeg.seq (RunSeg.seq s1 s2 rfl) s3 rfl).congr rfl rfl rfl (by simp)


/-! ## Rendering -/

theorem localName_zero : Decompile.Convert.localName 0 = "x_0" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Decompile.Convert.localName 1 = "x_1" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    (Nat.digitChar_eq_one.2 rfl : Nat.digitChar 1 = '1')]
  rfl

theorem binLvl_ge (o : Silmaril.Wasm.IntBinOp) : 5 ≤ binLvl o := by
  cases o <;> simp [binLvl]

/-- At any precedence up to 5 a tree is printed without outer parentheses. -/
theorem opText_low {p : Nat} (hp : p ≤ 5) : ∀ e : OpTree, opText p e = opText 0 e
  | .param _ => rfl
  | .bin o _ _ => by
    have := binLvl_ge o
    have h1 : ¬ binLvl o < p := by omega
    have h2 : ¬ binLvl o < 0 := by omega
    simp only [opText, h1, h2, ↓reduceIte]

theorem isBlockLike_wax : ∀ e : OpTree, Render.isBlockLike e.wax = false
  | .param _ => rfl
  | .bin o _ _ => by
    cases o <;> rfl

theorem startsWithBlock_wax : ∀ e : OpTree, Render.startsWithBlock e.wax = false
  | .param _ => rfl
  | .bin o a _ => by
    have ha := startsWithBlock_wax a
    have hb := isBlockLike_wax a
    cases o <;>
    simp [OpTree.wax, binBody, Decompile.Convert.intBinOp, Decompile.Convert.mk, Instr.noLoc,
      Instr.ofDesc, Decompile.Convert.method, Render.startsWithBlock, ha, hb] <;> rfl

theorem run_bytes : "run".toUTF8.toList = [114, 117, 110] := by with_unfolding_all decide

theorem stringLit_run :
    (Render.stringLit "run".toUTF8.toList).toList = ['"', 'r', 'u', 'n', '"'] := by
  rw [run_bytes, Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_toList]; decide

set_option linter.unusedSimpArgs false in
/-- **The renderer prints the module as `treeText`.** -/
theorem render_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Render.render (treeAst t e) = .ok (String.ofList (treeText t e)) := by
  have hb := Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree 1 e Render.pStmt
  have hr : (Render.stringLit "run".toByteArray.toList).toList = ['"', 'r', 'u', 'n', '"'] :=
    stringLit_run
  rw [opText_low (by decide)] at hb
  cases t <;>
  simp [Render.render, treeAst, treeField, Render.field, Decompile.Convert.L, Located.noLoc,
    Decompile.Convert.ident, Decompile.Convert.stringAttr, Render.attributes, Render.attr,
    Render.subType, Render.funcType, Render.valType, Render.braced, Render.stmts, Render.indent,
    hb, Decompile.Convert.numType, Render.resultType, bind, Except.bind, pure, Except.pure,
    toString, startsWithBlock_wax, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr,
    Render.desc, typeName_zero, funcName_zero, localName_zero, localName_one, treeText,
    modPrefix] <;>
  (rw [← String.toList_inj]; simp [hr])

/-! ## Lexing -/

theorem opText_ascii : ∀ (p : Nat) (e : OpTree),
    (opText p e).all (fun c => decide (c.toNat < 128)) = true
  | _, .param k => by
    obtain ⟨d, hd, hd01⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.localName_toList k
    simp only [opText, hd]
    rcases hd01 with rfl | rfl <;> decide
  | p, .bin o a b => by
    have hrot : (rotName o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      obtain ⟨x, hx, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.rotName_toList (o := o)
      rw [hx]; rcases hxv with rfl | rfl <;> decide
    have hs : (binSpell o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases o <;> (try (rename_i s; cases s)) <;> decide
    simp only [opText]
    split <;> split <;>
      simp [List.all_append, List.all_cons, opText_ascii, hrot, hs]

theorem modPrefix_length (t : Silmaril.Wasm.IntType) : (modPrefix t).toList.length = 95 := by
  cases t <;> decide

theorem seg_prefix {src : LexSource} (t : Silmaril.Wasm.IntType) {x0 : Char} {X : List Char}
    (hX : src.chars.toList = [] ++ (modPrefix t).toList ++ x0 :: X) (h1 : x0 ≠ ' ')
    (h2 : x0 ≠ '\t') : RunSeg src 0 95 54 (prefixKinds t) := by
  cases t
  · exact seg_prefix_i32 hX h1 h2
  · exact seg_prefix_i64 hX h1 h2

theorem treeText_ascii (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ascii (treeText t e) = true := by
  have hp : (modPrefix t).toList.all (fun c => decide (c.toNat < 128)) = true := by
    cases t <;> decide
  simp only [ascii, treeText, List.all_append, hp, opText_ascii, Bool.true_and]
  decide

/-- **The lexer reads the module text as `treeKinds`.** -/
theorem lex_treeText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ ts, lex (String.ofList (treeText t e)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = treeKinds t e := by
  have ha : ascii (String.ofList (treeText t e)).toList = true := by
    rw [String.toList_ofList]; exact treeText_ascii t e
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = (treeText t e).length := by rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (String.ofList (treeText t e)).toUTF8.size⟩ :
    LexSource) = src at hX ⊢
  obtain ⟨x0, r, hx0, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.opText_head e 0
  have hne := Proofs.Wasm.Wax.Full.LexInt.OpTree.head_ne hxv
  have s1 := seg_prefix (src := src) t (x0 := x0) (X := r ++ ";\n}\n".toList) (by
    rw [hX, treeText, hx0]; simp) hne.1 hne.2
  obtain ⟨n2, s2⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e 0 (src := src)
    (pre := (modPrefix t).toList) (post := "\n}\n".toList) (c := ';') (by
      rw [hX, treeText]; simp) (.inr (.inr (.inr rfl)))
  have s3 := ManyConst.seg_D (src := src) (pre := (modPrefix t).toList ++ opText 0 e) (X := [])
    (by rw [hX, treeText]; simp [ManyConst.FD])
  have s := RunSeg.seq (RunSeg.seq s1 s2 (modPrefix_length t).symm) s3 (by simp)
  have hsize : ((modPrefix t).toList ++ opText 0 e).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX, treeText]; simp; omega
  have hcat : ((modPrefix t).toList ++ opText 0 e).length =
      (modPrefix t).toList.length + (opText 0 e).length := List.length_append
  have hlen : (treeText t e).length = (modPrefix t).toList.length + (opText 0 e).length + 4 := by
    simp [treeText]; omega
  have hle := s.1
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s hsize ((treeText t e).length + 1 - (54 + n2 + 4))
  rw [hdsize, show (treeText t e).length + 2 =
    ((treeText t e).length + 1 - (54 + n2 + 4)) + 1 + (54 + n2 + 4) by
      rw [modPrefix_length] at hlen hcat; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts]
  cases t <;>
    simp [prefixKinds, treeKinds, tyName, funcName_zero, localName_zero, localName_one] <;>
    with_unfolding_all decide

/-- **`Task.renderLexTree t e`**, for every integer type and tree. -/
theorem renderLexTree (t : Silmaril.Wasm.IntType) (e : OpTree) : Task.renderLexTree t e := by
  obtain ⟨ts, hlex, hts⟩ := lex_treeText t e
  exact ⟨_, ts, render_treeAst t e, hlex, hts⟩

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
