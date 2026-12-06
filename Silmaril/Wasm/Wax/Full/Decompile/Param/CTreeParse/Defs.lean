module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse

open Silmaril.Wasm.Wax.Full

/-- The non-negative i32 literal token window consumed by the first CTree leaf theorem. -/
def i32LitKinds (b : BitVec 32) : List Token :=
  [.int (toString b.toInt.natAbs)]

/-- The signed i32 literal token window, with the production unary minus. -/
def i32NegLitKinds (b : BitVec 32) : List Token :=
  [.minus, .int (toString b.toInt.natAbs)]

/-- The parenthesized i64 literal token window, including its required ascription. -/
def i64LitKinds (b : BitVec 64) : List Token :=
  [.lparen, .int (toString b.toInt.natAbs), .colon, .ident "i64", .rparen]

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
