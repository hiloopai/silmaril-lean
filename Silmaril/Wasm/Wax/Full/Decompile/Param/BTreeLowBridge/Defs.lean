module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # `BTree` bridge: the hint fact

`BTree.Shaped` (`BTreeElab.Defs`) allows any hints at every node, because elaboration does not
read them. Production lowering does read them, so `BTree.LowTyped` (`BTreeLowerBody.Defs`) requires
empty hints. `BTree.NoHints e i` says every node of `i` along `e` has empty hints
(`Lower.Hints.isEmpty`): leaves, operators, and blocks, the body included. A rotation's own
hints are not constrained: elaboration drops them (its typed node has no hints), so only its
receiver and argument are. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every node of `i`, along `e`, has empty hints. -/
def BTree.NoHints : BTree → Instr Loc → Prop
  | .local _, .mk _ _ h => Lower.Hints.isEmpty h = true
  | .bin _ a b, .mk (.binOp _ ia ib) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | .bin _ a b, .mk (.call (.mk (.structGet ia _) _ _) [ib]) _ _ => a.NoHints ia ∧ b.NoHints ib
  | .blk e, .mk (.block _ _ ⟨[ie], _⟩) _ h => Lower.Hints.isEmpty h = true ∧ e.NoHints ie
  | _, _ => True

end Silmaril.Wasm.Wax.Full.Decompile.Param
