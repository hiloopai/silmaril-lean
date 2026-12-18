module

import Silmaril.SSA.StagePrefix.Thms
import all tests.ssa.«stage-prefix».Heap
import all tests.ssa.«stage-link».Suffix
import all tests.ssa.«stage-link».Binding

/-! At Krishnaswami's lazy layer, being in the marking predicate allows
a marked collection. A shut gate with no exception still blocks it. -/

namespace SSA.Pool.StagePrefix.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev AllMarked (_ : E.Q) := True
abbrev eager := Env.lazyOf M Std.Fml.sem E ∅ (StageLink.Rs ∅ J StageLink.Binding.body read) AllMarked

private theorem resume :
    LzThr M Std.Fml.sem (SSA.SC.Pool.Env.liberal M Std.Fml.sem E AllMarked) ∅
      (StageLink.Rs ∅ J StageLink.Binding.body read) StageLink.Binding.before B B label after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, prod, _⟩ := LzThr.cont_start cont
  refine LzThr.resume (Finset.notMem_empty _) (Finset.notMem_empty _) ?_ ?_ prod
  · exact (StageLink.Rs.inr_iff hc ht hj ()).mpr ⟨1, True.intro, rfl, (exit 1).symm⟩
  · intro s _ _ π hπ
    rw [Tree.smul_ret]
    exact congrArg (fun a => Tree.ret (Val.name a)) (hπ 1 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_singleton_self 1))))

theorem initialMark : AllMarked old.env ∧ (sys M Std.Fml.sem eager).move initial true src := by
  have act : eager.move initial.2.2 B B label true src.2.2 := by
    refine ⟨.inl ⟨resume, fun _ => True.intro, Finset.disjoint_empty_right _⟩, Finset.disjoint_empty_right _,
      ?_, Finset.subset_union_right.trans Finset.subset_union_left, fun _ _ e => (nomatch e)⟩
    change Disjoint label.names (∅ ∪ B)
    rw [Finset.empty_union]
    exact (by decide : Disjoint D B).mono_left (mv.given_subset knownPool)
  have part : eager.part initial.2.2 = emp := LzSt.shown_start _ _ _
  exact ⟨True.intro, EMove.mk (part.symm ▸ fit) act (part.symm ▸ mv) ⟨_, fitAfter⟩ fresh⟩

/-- This particular first move passes a shut gate precisely by exception. -/
theorem exceptionIff (ok : eager.Q → Prop) :
    (sys M Std.Fml.sem (eager.gate ok)).move shut true (flagged src true) ↔ ok initial.2.2 := by
  constructor
  · intro h
    rcases ((gate_move_iff (b := false) (acc := true)).mp h).2 with bad | allowed | keep
    · cases bad
    · exact allowed
    · exact (noKey keep).elim
  · intro h
    exact gate_move_iff.mpr ⟨initialMark.2, .inr (.inl h)⟩

end
end SSA.Pool.StagePrefix.Example
