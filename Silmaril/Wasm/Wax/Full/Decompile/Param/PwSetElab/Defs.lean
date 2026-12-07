module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs

@[expose] public section

/-! # A parameter write `x_k = v` with an operator-tree value, at any source locations

`OpTree.SetShaped k e j`: the statement `j` is `x_k = v` (a plain `set`, no compound operator)
whose value `v` is `e.wax` up to locations and hints (`OpTree.Shaped`). The target is any
identifier named `x_k`, at any location.

`OpTree.typedSetAt e j c` is the typed statement the elaborator builds: the `set` node keeps
`j`'s target, location and hints, carries no cells, and its value is `e.typedAt v c`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `j` is the write `x_k = v` of a value shaped as `e`. -/
def OpTree.SetShaped (k : Fin 2) (e : OpTree) (j : Instr Loc) : Prop :=
  ∃ x v info hints, j = .mk (.set x none v) info hints ∧ x.desc = Convert.localName k.val ∧
    e.Shaped v

/-- The typed write the elaborator builds for a `set` statement whose value is shaped as `e`,
with the value's cells numbered from `c`. -/
def OpTree.typedSetAt (e : OpTree) : Instr Loc → Nat → TypedInstr
  | .mk (.set x op v) info hints, c => .mk (.set x op (e.typedAt v c)) (annot #[] info) hints
  | _, _ => .mk .nop (annot #[] Loc.dummy) {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
