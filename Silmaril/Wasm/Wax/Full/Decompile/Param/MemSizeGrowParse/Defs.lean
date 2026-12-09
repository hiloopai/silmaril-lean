module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs

@[expose] public section

/-! # Token kinds of the generated memory calls and their zero-parameter function -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open MemSizeGrow

def kinds : Chain → List Token
  | .size x => [.ident (Convert.memName x.toNat), .dot, .ident "size", .lparen, .rparen]
  | .grow x d => [.ident (Convert.memName x.toNat), .dot, .ident "grow", .lparen] ++ kinds d ++ [.rparen]

def resultTy : Wasm.AddrType → SType
  | .i32 => .i32
  | .i64 => .i64

def fnKinds (a : Wasm.AddrType) (e : Chain) : List Token :=
  [.fn, .ident "f_0", .colon, .ident "t_0", .lparen, .rparen, .arrow,
    .ident (resultTy a).name, .lbrace] ++ kinds e ++ [.semi, .rbrace]

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse
