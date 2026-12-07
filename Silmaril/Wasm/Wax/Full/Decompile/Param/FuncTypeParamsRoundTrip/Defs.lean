module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Defs

/-! # Rendered text of declarations with named or unnamed parameters

The *text* side of `FuncTypeParamsParse` (#9469), which works at the token level: the characters
production `Render.field` prints for `typeDeclPTarget tn ps rs`, and the lexical spelling condition
on parameter names.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip

/-- One rendered parameter: `x: T` or `T`. -/
def pItemText : PItem → String
  | (some x, T) => x ++ ": " ++ T.name
  | (none, T) => T.name

/-- The rendered parameter list, joined by `", "`. -/
def pListText (ps : List PItem) : String := ", ".intercalate (ps.map pItemText)

/-- The rendered declaration `type tn = fn(p₁, …, pₖ)<results>;` and its newline. -/
def typeDeclPText (tn : String) (ps : List PItem) (rs : List SType) : String :=
  "type " ++ tn ++ " = fn(" ++ pListText ps ++ ")" ++ resListText rs ++ ";\n"

/-- **The lexical spelling condition on parameter names**: every name lexes as one identifier
before its `:`. -/
def NamesOk (ps : List PItem) : Prop := ∀ p ∈ ps, ∀ x, p.1 = some x → IdentOk x ':' = true

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip
