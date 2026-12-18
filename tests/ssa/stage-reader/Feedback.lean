module

import Silmaril.SSA.StageReader.Thms
import Silmaril.SSA.StagePrefix.Gate.Thms
import all tests.ssa.«stage-reader».Loop
import all tests.ssa.«stage-valid».Feedback
import all tests.ssa.«stage-valid».Fork
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Suffix

/-! A marked prefix and actual feedback with a surviving child on Neel Krishnaswami’s standard heap. -/

namespace SSA.Pool.StageReader.Client

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open SSA.Pool.StageLink.Binding renaming body → original
open SSA.Pool.StageValid.Client.Fork
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open StagePrefix (flagged beside)

abbrev P := StagePrefix.before M Std.Fml.sem H
abbrev u := flagged (entry child) false
abbrev opened := flagged (entry child) true
abbrev w := flagged (ready child) true
abbrev go := Tree.go publicBody

private theorem libpart : lib.part old = emp := SSA.SC.Pool.stripTok_empty _

private theorem markedStart : P.move u true opened := by
  have ok := boundary.ready
  have f := boundary.stage.fit
  obtain ⟨_, hw⟩ := f
  have mv := tick ok ⟨_, fitsAt_one_cast hw⟩ false
  rw [libpart] at mv
  exact mv

private theorem path : P.Reach opened w := by
  have part : H.part opened.2.2 = emp := LzSt.shown_start _ _ _
  have st : P.step opened (D ∪ {1} ∪ supp (emp : Heap ℕ), raised child, opened.2.2) :=
    EStep.mk (part := H.part) (q := opened.2.2) (part.symm ▸ fits child) (part.symm ▸ spawn child) fresh
  simp only [supp_emp, Finset.union_empty] at st
  have head : (raised child).pool.val 0 = some (parent, handle) := FMap.val_insert_self ..
  obtain ⟨z, hz, eq⟩ := (spawn child).fitsAt_fst (fits child) (by
    intro k v κ r ht
    have e : (pool child).pool.val 0 = some (launch child, emp) := FMap.val_single_self ..
    cases Tree.node_act_inj (congrArg Prod.fst (Option.some.inj (e.symm.trans ht))))
  have ret : P.step (names, raised child, opened.2.2) (names ∪ ∅ ∪ supp z.1, out child, opened.2.2) :=
    EStep.mk (part := H.part) (q := opened.2.2) (part.symm ▸ hz) (.ret head)
      (Finset.disjoint_empty_left _)
  change z.1 = (emp : Heap ℕ) at eq
  rw [eq, supp_emp, Finset.union_empty, Finset.union_empty] at ret
  exact (Relation.ReflTransGen.single (.inl st)).tail (.inl ret)

private theorem resumedStart : Resumed M Std.Fml.sem E ∅ go (beside u) origin := by
  have bound : Tree.bind (publicBody ()) go = Tree.dagger publicBody () := (Tree.dagger_fix _ _).symm
  have br := resumed_one bound boundary.joined D
  dsimp only at br
  rw [libpart] at br
  exact br

/-- Take an external mark, fork, return the handle, then collect. The selected
observer serves the original marked loop and the joined public loop. -/
theorem allocatingFeedback :
    ∃ s₁ s₂, (sys M Std.Fml.sem E).move origin true s₁ ∧ (sys M Std.Fml.sem E).Reach s₁ s₂ ∧
    ∃ (K : Finset ℕ) (q : SSA.SC.Pool.LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y E.Q), ∃ π m,
      names ∪ make ⊆ K ∧ LibOk E ∅ q ∧ q.pool.pool.val 1 = some (Tree.bind child go, emp) ∧
      ∀ av : Finset ℕ, ∃ (a : ℕ) (j : Finset ℕ), Disjoint j (av ∪ K) ∧
        Supports (↑(K ∪ j) : Set ℕ) a ∧ (a, handle) ∈ J (K ∪ j) ∧
        Next M Std.Fml.sem E Heap.dom J₀ post ∅ ∅ original publicBody read (K ∪ j)
          (rest child).toTbl 0 a handle none q π s₂ m := by
  obtain ⟨sw, mark⟩ := StagePrefix.move go (show StagePrefix.AtStart (E := E) u from rfl) markedStart
  obtain ⟨s₁, yes, rel⟩ := resumedStart.mark back mark.1
  have projected := (StagePrefix.reach go sw path).2
  obtain ⟨_, reach, rfl⟩ := StagePrefix.before_sim.reach rfl projected
  obtain ⟨s₂, tail, π, ⟨D₀, v, q⟩, m, br, joined⟩ := rel.reach back reach
  have same : q = old := br.q_eq
  subst q
  have pre := beforeCollection (round D emp).sup
  have val := init.reach (returnedHandle child)
  obtain ⟨z, hz⟩ := val.here.1.fits
  have f : FitsAt Std.Fml.sem (out child) emp z := part ▸ hz
  obtain ⟨_, _, step, _, inf⟩ := markedAllocation
  have run : Infs M Std.Fml.sem L (names ∪ make ∪ supp z.1) (rest child) (.inl last) := by
    rw [reserved pre f]
    exact Sys.Inf.of_reach (.single (.inl step)) inf
  obtain ⟨_, _, bs, obs, _, receipt, valid, all⟩ :=
    feedback hyp subset_rfl hj back pre br joined f follow (takeHandle child) (by decide) val run
  let K := names ∪ make ∪ supp (𝔸 := ℕ) z.1 ∪ (bs.map Prod.snd).toFinset
  refine ⟨s₁, s₂, yes, tail, K, obs, π, m, Finset.subset_union_left.trans Finset.subset_union_left,
    valid, ?_, ?_⟩
  · have none : last.env.pool.pool.val 1 = none := rfl
    rw [receipt.children 1, none, untouched child]
    rfl
  intro av
  obtain ⟨a, j, hd, supported, _, mem, enter⟩ := all av
  exact ⟨a, j, hd, supported, mem, enter⟩

/-- The feedback alternative of the backward stage is inhabited. -/
theorem reentry : AfterMark M Std.Fml.sem E Heap.dom J₀ post ∅ ∅ original publicBody read D 0 origin := by
  obtain ⟨s₁, s₂, yes, tail, K, obs, π, m, sub, valid, _, all⟩ := allocatingFeedback
  refine ⟨origin, s₁, s₂, .refl _, yes, tail, K, (rest child).toTbl, (), handle, none, obs, π, m,
    (Finset.subset_union_left.trans Finset.subset_union_left).trans sub, True.intro, valid, ?_⟩
  intro av
  obtain ⟨a, j, dis, sup, mem, next⟩ := all av
  exact ⟨a, j, dis, sup, rfl, mem, next⟩

end
end SSA.Pool.StageReader.Client
