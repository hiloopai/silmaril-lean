module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Defs

/-! # Two inlined rows with cross jumps, one reified

`twoInl` has two inlined rows.
- Row `0` polls, polls again, then jumps to row `1`.
- Row `1` polls, polls again, then jumps to row `0`.

`reified = twoInl.uninline0 pollSeg (pollTo 1)` reifies row `0`:
- row `0` is its first poll, continuing to the fresh row `2`;
- row `1` is still the inlined row (`row1'`);
- row `2` is row `0`'s continuation, which jumps to row `1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.UninlineExample

open RunExample (PollOp)
open InlineExample (exitTy pollSeg pollSegW)
open InlineRowExample (rowTy pollTo pollToW row0 append_units)

local notation "Un" => (Ty.unit : Ty Unit)

/-- Row `1`, inlined: poll, poll again, then jump to row `0`. -/
def row1 : RowChain PollOp rowTy exitTy Un := .cons Un pollSegW (.last (pollToW 0))

def twoInl : FiniteCFG PollOp 2 1 0 := ⟨.br 0 .unit, ![row0.code, row1.code]⟩

def twoInlW : Witness twoInl BoundCtx.nil rowTy exitTy where
  entry := Body.br 0 ⟨.unit, castLD (append_units 0).symm .unit⟩
  block j := Fin.cases row0.codeW (fun k => Fin.cases row1.codeW (fun k => k.elim0) k) j

abbrev rowTy3 : Fin 3 → Ty Unit := fun _ => Un

/-- Row `0` reified, with one fresh row. -/
def reified : FiniteCFG PollOp 3 1 0 := twoInl.uninline0 pollSeg (pollTo 1)

def reifiedW : Witness reified BoundCtx.nil rowTy3 exitTy :=
  Witness.uninline0 twoInlW pollSegW (pollToW 1) rowTy3 (fun _ => rfl) rfl

/-- Row `1`, still inlined in the reified graph. -/
def row1' : RowChain PollOp rowTy3 exitTy Un := row1.reindex Fin.castSucc (fun _ => rfl)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.UninlineExample
