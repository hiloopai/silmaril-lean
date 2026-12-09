module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundEmptyParse

/-! # Render, lex and parse the two-parameter `run` module with an empty body

`parseString_render_boundEmpty`: for each integer type `T`, production `Render.render` prints
`boundModuleAst T []` as `… fn f_0: t_0(x_0: T, x_1: T) -> T {}`. Production `parseString` (UTF-8,
`lex`, `parseTokens`) reads it back to the same module, up to locations. There are no hypotheses.
The pieces are `lex_boundEmpty` and #8818's `parseTokens_bstmts` at the empty statement list.

This is the empty case beside the non-empty generated bodies of #8826. No name resolution,
typing, lowering or elaboration is claimed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Render, lex and parse** the two-parameter `run` module with an empty body. -/
theorem parseString_render_boundEmpty (t : Silmaril.Wasm.IntType) :
    ∃ s p, Render.render (boundModuleAst t []) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BoundEmptyParse.parseString_render_boundEmpty t

end Silmaril.Wasm.Wax.Full.Decompile.Param
