module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs

@[expose] public section

/-! # Wax's native text of the shared single-function module, around an open body

`headerText t` renders the common header `waxHeader t`, the lines that both the operator-tree
and constant-tree renderings start with. They are the type field, then the function's head,
signature and (empty) locals, each line followed by a newline, as `Wat.renderModule` joins
lines. `oneFuncText t s` places a rendered body `s` between that header and the function's
closing `)` line. `flatBodyText is` is the body text of flat `straightWords` instructions.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The common header, rendered. -/
def headerText (t : Silmaril.Wasm.IntType) : String :=
  String.join ((waxHeader t).map fun l => l.render ++ "\n")

/-- The module text around a rendered body `s`. -/
def oneFuncText (t : Silmaril.Wasm.IntType) (s : String) : String :=
  headerText t ++ s ++ ")\n"

/-- A body of `straightWords` instructions rendered flat at depth `1`: one line per
instruction, as `FlatLineLex`'s `renderInstrs_flat` gives it. -/
def flatBodyText (is : List Target.TInstr) : String :=
  String.join (is.map fun i => (⟨1, flatText (straightWords i)⟩ : Wat.Line).render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
