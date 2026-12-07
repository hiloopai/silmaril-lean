module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs

@[expose] public section

/-! # Writes to and reads of an arbitrary bound local

`OpTree.SetLocal k e j`: `j` is the write `x_k = v` to any local index `k`, with `v` shaped as `e`
and no hints on the `set` node or in `v`. This generalizes `PwSetReady`, whose target is a
parameter.

`GetLocal k j`: `j` is the read `x_k` of any local index `k`, with no hints.
`typedGetAt j c` is the typed read the elaborator builds, with its value in cell `c`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `j` is `x_k = v` with `v` shaped as `e`, and no hints. -/
def OpTree.SetLocal (k : Nat) (e : OpTree) (j : Instr Loc) : Prop :=
  ∃ x v info hints, j = .mk (.set x none v) info hints ∧ x.desc = Convert.localName k ∧
    e.Shaped v ∧ Lower.Hints.isEmpty hints = true ∧ e.NoHints v

/-- `j` is the read `x_k`, with no hints. -/
def GetLocal (k : Nat) (j : Instr Loc) : Prop :=
  ∃ x info hints, j = .mk (.get x) info hints ∧ x.desc = Convert.localName k ∧
    Lower.Hints.isEmpty hints = true

/-- The typed read, its value in cell `c`. -/
def typedGetAt : Instr Loc → Nat → TypedInstr
  | .mk (.get x) info hints, c => .mk (.get x) (annot #[c] info) hints
  | _, _ => .mk .nop (annot #[] Loc.dummy) {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
