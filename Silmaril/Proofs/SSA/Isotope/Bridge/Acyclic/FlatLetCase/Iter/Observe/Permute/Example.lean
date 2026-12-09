module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Rows
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example

/-! # Proofs: an inlined row at row `1` -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PermuteExample

open RunExample (PollOp)
open InlineRowExample (pollTo row0 twoRow)

theorem swapRow_entry : swapRow.entry = .br 1 .unit := rfl

theorem swapRow_row0 : swapRow.block 0 = pollTo 1 := rfl

theorem swapRow_row1 : swapRow.block 1 = row1.code := by
  rw [row1, RowChain.code_relabel]
  rfl

theorem row1_not_oneRequest : oneRequestBlock (swapRow.block 1) = false := rfl

theorem row1_oneRequest : row1.OneRequest := RowChain.oneRequest_relabel _ row0 InlineRowExample.row0_oneRequest

theorem swapRow_others (k : Fin 2) (h : k ≠ 1) : oneRequestBlock (swapRow.block k) = true := by
  fin_cases k
  · rfl
  · exact absurd rfl h

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PermuteExample
