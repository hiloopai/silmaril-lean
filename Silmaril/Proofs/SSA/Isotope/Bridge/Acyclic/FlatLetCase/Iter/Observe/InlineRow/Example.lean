module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example

/-! # Proofs: two rows with a cross-block jump -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample

open RunExample (PollOp)

theorem twoRow_row : twoRow.block 0 = row0.code := rfl

theorem row0_not_oneRequest : oneRequestBlock row0.code = false := rfl

theorem row0_jumps : row0.lastSeg = pollTo 1 := rfl

theorem row0_oneRequest : row0.OneRequest :=
  ⟨fun s hs => by simp only [row0, RowChain.mids, List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; rfl, rfl⟩

theorem splitRow_oneRequest : splitRow.OneRequest := ⟨fun s hs => by simp [splitRow, RowChain.mids] at hs, rfl⟩

theorem oneRow_oneRequest : oneRow.OneRequest := ⟨fun s hs => by simp [oneRow, RowChain.mids] at hs, rfl⟩

theorem twoRow_tail (j : Fin 1) : oneRequestBlock (twoRow.block j.succ) = true := by
  fin_cases j; rfl

theorem threeSplit_tail (j : Fin 2) : oneRequestBlock (threeSplit.block j.succ) = true := by
  fin_cases j <;> rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample
