module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Survive
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example

/-! # Proofs: two inlined rows with cross jumps, one reified -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.UninlineExample

open RunExample (PollOp)
open InlineExample (pollSeg)
open InlineRowExample (pollTo row0)

theorem twoInl_row0 : twoInl.block 0 = Flat.inlineAt (pollTo 1) pollSeg := rfl

theorem twoInl_not_oneRequest :
    oneRequestBlock (twoInl.block 0) = false ∧ oneRequestBlock (twoInl.block 1) = false := ⟨rfl, rfl⟩

theorem reified_row1 : reified.block 1 = row1'.code := by
  rw [row1', RowChain.code_reindex]
  rfl

theorem reified_rows :
    oneRequestBlock (reified.block 0) = true ∧ oneRequestBlock (reified.block 2) = true ∧
      oneRequestBlock (reified.block 1) = false := ⟨rfl, rfl, rfl⟩

theorem reified_entry : reified.entry = .br 0 .unit := rfl

theorem row1'_oneRequest : row1'.OneRequest :=
  RowChain.oneRequest_reindex _ _ row1 ⟨fun s hs => by
    simp only [row1, RowChain.mids, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    rfl, rfl⟩

theorem reified_others (k : Fin 3) (h : k ≠ 1) : oneRequestBlock (reified.block k) = true := by
  fin_cases k
  · rfl
  · exact absurd rfl h
  · rfl

/-- The step on `twoInl`. -/
theorem twoInl_step :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm twoInl InlineRowExample.rowTy) (graphTm reified rowTy3)
      (LambdaSSA.Region.packedExitType (List.ofFn InlineExample.exitTy)) :=
  uninline0_equiv' twoInlW InlineExample.pollSegW (InlineRowExample.pollToW 1) rfl rowTy3 (fun _ => rfl) rfl
    (i := 0) (a := .unit) rfl (by decide) .unit

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.UninlineExample
