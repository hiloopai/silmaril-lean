module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Formats.SExp.WatRender.Defs

@[expose] public section

/-! # The production lexer's tokens for the common header

`headerToks t` lists the tokens the production lexer reads from the common header
`headerText t`: the whole type field `waxTypeTree t`, then the function field's opening
parenthesis and its head `waxFuncHead t`. The function field is still open at that point. Its
body and its closing `)` come later in the text.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

/-- The header's tokens: the type field, then the open function field's head. -/
def headerToks (t : Silmaril.Wasm.IntType) : List Tok :=
  toks (waxTypeTree t) ++ .lp :: elemToks (waxFuncHead t)

end Silmaril.Wasm.Wax.Full.Decompile.Param
