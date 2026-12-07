module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs

/-! # Empty hints on a located `KTree` body

`KTree.NoHints c i` says that every hint the typed tree `c.typedAt i k` keeps from the source
`i` is empty: on parameters, infix operators and calls. A rotation's typed node carries no
hints whatever the source's are (`KTree.typedAt`), so its source hints are not constrained.
Lowering attaches a node's hints to its last instruction (`Lower.attachHintsLast`), so this is
what `KTree.LowTyped` needs of the source beyond `KTree.Shaped`. The parser's located body
satisfies it: relocation to `Loc.dummy` gives `c.wax`, whose hints are all `{}`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every hint `c.typedAt i k` keeps from `i` is empty. -/
def KTree.NoHints {t : Silmaril.Wasm.IntType} : KTree t → Instr Loc → Prop
  | .param _, .mk _ _ h => Lower.Hints.isEmpty h = true
  | .bin _ a b, .mk (.binOp _ ia ib) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | .bin _ a b, .mk (.call (.mk (.structGet ia _) _ _) [ib]) _ _ => a.NoHints ia ∧ b.NoHints ib
  | .call _ a b, .mk (.call _ [ia, ib]) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | _, _ => True

end Silmaril.Wasm.Wax.Full.Decompile.Param
