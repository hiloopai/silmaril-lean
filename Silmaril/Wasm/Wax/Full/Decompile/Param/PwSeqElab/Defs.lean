module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs

@[expose] public section

/-! # The typed body of a parameter-write function

`pwTypedSets ws js c` is the list of typed writes the elaborator builds for the statements `js`,
written as `ws` (`OpTree.typedSetAt`), with cells numbered from `c` in statement order.
`pwLeaves ws` is the number of cells they take.

`PwSetReady w j`: `j` is the write `x_k = v` for `w = (k, e)`, with `v` shaped as `e` and no hints
on the `set` node or in `v`. This is what relocating the decompiler's write leaves. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The typed writes, cells numbered from `c` in statement order. -/
def pwTypedSets : List (Fin 2 × OpTree) → List (Instr Loc) → Nat → List TypedInstr
  | w :: ws, j :: js, c => w.2.typedSetAt j c :: pwTypedSets ws js (c + w.2.leaves)
  | _, _, _ => []

/-- The number of cells the writes' values take. -/
def pwLeaves (ws : List (Fin 2 × OpTree)) : Nat := (ws.map (·.2.leaves)).sum

/-- `j` is the write `x_k = v` of `w = (k, e)`, with no hints. -/
def PwSetReady (w : Fin 2 × OpTree) (j : Instr Loc) : Prop :=
  ∃ x v info hints, j = .mk (.set x none v) info hints ∧
    x.desc = Convert.localName w.1.val ∧ w.2.Shaped v ∧ Lower.Hints.isEmpty hints = true ∧
    w.2.NoHints v

end Silmaril.Wasm.Wax.Full.Decompile.Param
