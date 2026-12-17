module

import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdCont.Thms
import Silmaril.SSA.KrishnaswamiForwardChain.Phase.PoolLazyFwdStart.Thms
import Silmaril.SSA.StandardLazyBack.Thms
import all tests.ssa.«unif-forward».Examples
import all tests.ssa.«lazy-back-start».Examples

/-! Independent application of Neel Krishnaswami's continuation theorem
to a returning thread on the standard SC heap. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V4e6bef02.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty markHeld_empty)
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool (RoundPool FwdHyp)
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdAt FwdMoveTo fwdStartOk)
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev reported := (source.dropThr 3).putOut 3 () emp
abbrev cleared := (reported.dropOut 3).dropTok 3
abbrev enlarged (s : Finset ℕ) := s ∪ ∅ ∪ supp (𝔸 := ℕ) (emp : R).1
abbrev returned : LazyReach.State S realEnv := (enlarged D, reported, realState.2.2)
abbrev pending : LazyReach.State S lazyEnv := (enlarged D, reported, lazyState.2.2)
abbrev resumed := (old.pool.setThr 3 (next ()) emp).putTok 3 none
abbrev finalState : LazyReach.State S realEnv := (enlarged (enlarged D), cleared, (resumed, emp, old))
abbrev fz (_ : Unit) : Val ℕ := .num 7
abbrev good (_ : Unit) (_ : R) := True
abbrev label : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit := .cont 3 () emp none

private theorem laws : FwdHyp M sem E fz owns ∅ Rs F id next good := by
  have named : E.Named ∅ :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  refine ⟨StandardLazyBack.backHyp named (fun π _ => (Val.smul_num π 7).symm),
    fun _ _ _ _ _ _ h => h.elim, fun _ _ _ h => h, fun _ _ _ => rfl,
    ?_, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  intro π _ z
  simp [next, Tree.smul_ret, Val.smul_num]

private theorem fit : FitsAt sem reported emp emp ∧ FitsAt sem cleared emp emp := by
  have base : FitsAt sem source emp emp := fitsAt_one (join_emp emp)
  constructor
  · refine ⟨SSA.V35c1ddb8.BigJoin.of_all_emp ?_, base.agree, base.good, Finset.disjoint_empty_left _⟩
    intro i hi
    simp [reported, source, Cfg.one, Cfg.slots, Cfg.putOut, Cfg.dropThr, Tbl.nil, tokOne] at hi
    rcases hi with rfl | rfl | rfl <;> simp [Cfg.part, reported, source, Cfg.putOut, Cfg.dropThr, Cfg.one]
  · refine ⟨SSA.V35c1ddb8.BigJoin.of_all_emp ?_, base.agree, base.good, Finset.disjoint_empty_left _⟩
    intro i hi
    simp [cleared, reported, source, Cfg.one, Cfg.slots, Cfg.putOut, Cfg.dropThr,
      Cfg.dropOut, Cfg.dropTok, Tbl.nil, tokOne] at hi
    rcases hi with rfl | rfl <;> rfl

/-- Both pools really return. Entry can be reapplied with a pending result. -/
theorem bothReturn : (sys M sem realEnv).step realState returned ∧
    (sys M sem lazyEnv).step lazyState pending ∧
    FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest returned pending := by
  have shown : lazyEnv.part lazyState.2.2 = emp := by
    change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ (emp : R)) = emp
    rw [Finset.sdiff_empty, stripTok_empty, markHeld_empty]
  have realFit : FitsAt sem source emp emp := fitsAt_one (join_emp emp)
  have lazyFit : FitsAt sem source (lazyEnv.part lazyState.2.2) emp := by rw [shown]; exact realFit
  have ret (p : R) : Step M sem source p 3 ∅ ∅ reported := Step.ret (by simp [source, Cfg.one])
  have r : (sys M sem realEnv).step realState returned :=
    EStep.mk realFit (ret _) (Finset.disjoint_empty_left _)
  have l : (sys M sem lazyEnv).step lazyState pending :=
    EStep.mk lazyFit (ret _) (Finset.disjoint_empty_left _)
  have start := (SSA.Vc314fd3e.SC.Pool.PreStart.step_of_free Heap.w1 Std.mt_noInventD16 pre
    (Finset.disjoint_empty_right _) l).2
  have same : RoundPool id reported reported := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro t
      by_cases h : t = 3 <;> simp [reported, source, Cfg.one, Cfg.putOut, Cfg.dropThr, h]
    · intro t
      cases reported.out.val t <;> rfl
  exact ⟨r, l, fwdStartOk E owns ∅ Rs F id next _ _ _ emp old D same rfl start start.known
    start.libConf start.tkFree start.gFree ⟨emp, fit.1⟩ rfl (Known.step Heap.w1 knownReal r)⟩

private theorem resume : RsThr M sem liberal next realState.2.2 ∅ ∅ label finalState.2.2 := by
  refine RsThr.resume (by simp [old, LibSt.start]) (by simp [old, LibSt.start]) ?_
  change BigJoin (resumed.part (SSA.SC.Pool.stripTok ∅ (emp : R))) resumed.slots emp
  rw [stripTok_empty]
  refine SSA.V35c1ddb8.BigJoin.of_all_emp ?_
  intro i hi
  simp [Cfg.slots, resumed, Cfg.setThr, Cfg.putTok, old, LibSt.start, Tbl.nil] at hi
  rcases hi with rfl | rfl | rfl <;> simp [Cfg.part, resumed, Cfg.setThr, Cfg.putTok, old, LibSt.start]

/-- Collection advances the real rest. The author's theorem constructs
the lazy move and related target. No general step or move law is assumed. -/
theorem collect :
    (sys M sem realEnv).move returned false finalState ∧
    FwdMoveTo M sem E owns ∅ Rs F id next 1 (enlarged D) false finalState pending := by
  have mv : Move sem reported emp label cleared emp :=
    Move.cont (by simp [reported, Cfg.putOut]) (join_emp emp) (join_emp emp)
  have mark : false = true → F old.env := by simp
  have rm : realEnv.move realState.2.2 ∅ ∅ label false finalState.2.2 := Or.inl ⟨resume, mark⟩
  refine ⟨EMove.mk fit.1 rm mv ⟨emp, fit.2⟩ (Finset.disjoint_empty_left _), ?_⟩
  refine fwdMoveContOk E fz owns ∅ Rs F id next good laws 1 [] ⟨∅⟩ beginRest
    (enlarged D) reported cleared realState.2.2 finalState.2.2 ∅ ∅ 3 () emp none emp pending false
    bothReturn.2.2 fit.1 resume mark mv ⟨emp, fit.2⟩ (Finset.disjoint_empty_left _)
    (fun _ _ _ => Finset.disjoint_empty_right _) (fun _ _ _ _ => trivial) rfl
    (fun h => (h rfl).elim) ?_
  intro _
  change ((FMap.empty.insert 3 ((), emp)).erase 3 : FMap ℕ (Unit × R)) = FMap.empty
  apply FMap.ext_val
  apply funext
  intro t
  by_cases h : t = 3 <;> simp [h]

end

end SSA.V4e6bef02.SC.Pool.Examples
