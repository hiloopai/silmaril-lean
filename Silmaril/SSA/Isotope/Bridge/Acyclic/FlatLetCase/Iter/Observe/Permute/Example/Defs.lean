module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Defs

/-! # An inlined row at row `1`, reached by jumps

`swapRow` is #8050's `twoRow` with its rows transposed.
- Row `1` is the inlined two-poll row (`row1 = row0.relabel (0 1)`); its last
  segment jumps to row `0`.
- Row `0` polls and on `inl` jumps to row `1`.
- The entry jumps to row `1`.

So every way into the inlined row is a jump to a nonzero row.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PermuteExample

open RunExample (PollOp)
open InlineExample (exitTy)
open InlineRowExample (rowTy row0 twoRow twoRowW)

local notation "Un" => (Ty.unit : Ty Unit)

def swapRow : FiniteCFG PollOp 2 1 0 := twoRow.permute (Equiv.swap 0 1)

def swapRowW : Witness swapRow BoundCtx.nil (fun j => rowTy (Equiv.swap 0 1 j)) exitTy :=
  twoRowW.permute (Equiv.swap 0 1)

/-- The inlined row, at row `1`. -/
def row1 : RowChain PollOp (fun j => rowTy (Equiv.swap 0 1 j)) exitTy Un := row0.relabel (Equiv.swap 0 1)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PermuteExample
