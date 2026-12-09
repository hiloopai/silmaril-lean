module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

def resultTy : Wasm.AddrType → SType
  | .i32 => .i32
  | .i64 => .i64

def fnKinds (a : Wasm.AddrType) (tokens : List Token) : List Token :=
  [.fn, .ident "f_0", .colon, .ident "t_0", .lparen, .rparen, .arrow,
    .ident (resultTy a).name, .lbrace] ++ tokens ++ [.semi, .rbrace]

def fnText (a : Wasm.AddrType) (text : String) : String :=
  "fn f_0: t_0() -> " ++ (resultTy a).name ++ " {\n    " ++ text ++ ";\n}\n"

/-- The singleton statement list consumes the body and semicolon, leaving the closing brace. -/
def BodyCursor (budget : Nat) (tokens : List Token) (wax : Instr Loc) : Prop :=
  ∀ {ts : Array LToken} {i n : Nat} {r : List Token}, budget ≤ n →
    (KL ts).drop i = tokens ++ .semi :: .rbrace :: r →
    ∃ y, frun (stmtList ts (n + 3)) i = .ok ([y], i + tokens.length + 1) ∧
      relocInstr Loc.dummy y = wax

/-- A lexer segment with one scalar of lookahead. -/
def Before (cs : List Char) (ks : List Token) (c : Char) : Prop :=
  ∀ (src : LexSource) (pre post : List Char), src.chars.toList = pre ++ cs ++ c :: post →
    ∃ n, RunSeg src pre.length (pre.length + cs.length) n ks

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource
