module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Defs

/-! # Rendered text of function-type declarations with any number of results

The *text* side of `FuncTypeResParse` (#9460), which works at the token level: the characters
production `Render.field` prints for `typeDeclRTarget tn ps rs`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip

/-- The rendered results: nothing, ` -> R`, or ` -> (R₁, …, Rₘ)`. -/
def resListText : List SType → String
  | [] => ""
  | [R] => " -> " ++ R.name
  | R :: S :: rest => " -> (" ++ tyListText (R :: S :: rest) ++ ")"

/-- The rendered declaration `type tn = fn(T₁, …, Tₖ)<results>;` and its newline. -/
def typeDeclRText (tn : String) (ps rs : List SType) : String :=
  "type " ++ tn ++ " = fn(" ++ tyListText ps ++ ")" ++ resListText rs ++ ";\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
