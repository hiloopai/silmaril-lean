module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Operator-tree signatures up to locations -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- A signature with parameters named `x_0`, `x_1` (any locations) of type `vt` and result
`[vt]`: `treeSign t` up to locations. -/
def TreeSignLike (t : Silmaril.Wasm.IntType) (s : FuncType) : Prop :=
  ∃ x0 x1 : Ident, x0.desc = Convert.localName 0 ∧ x1.desc = Convert.localName 1 ∧
    s.params.map (·.desc) =
      [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))] ∧
    s.results = [Convert.numType (.int t)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
