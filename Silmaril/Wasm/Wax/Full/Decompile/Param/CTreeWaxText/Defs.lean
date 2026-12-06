module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs

@[expose] public section

/-! # The exact layout of Wax's rendering of a lowered constant tree

`ctreeWaxText t c` is the text `Wat.renderModule .plain (ctreeLowered t c)` produces. It is the
operator-tree layout (`waxHeader t`, one `bodyLine` per body instruction at depth 1, and a
closing `)`), with body `c.tcode`. A constant `lit b` is the single line of
`Wat.plain (.const (tconst t b))`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- All lines of the rendering. -/
def ctreeWaxLines (t : Silmaril.Wasm.IntType) (c : CTree t) : List Wat.Line :=
  waxHeader t ++ c.tcode.map bodyLine ++ [⟨0, ")"⟩]

/-- The rendered text, each line followed by a newline, as `renderModule` joins lines. -/
def ctreeWaxText (t : Silmaril.Wasm.IntType) (c : CTree t) : String :=
  String.join ((ctreeWaxLines t c).map fun l => l.render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
