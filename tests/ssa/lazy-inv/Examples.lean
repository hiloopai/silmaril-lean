module

import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Defs

/-! Independent test of the persistent ghost in Neel Krishnaswami's
SC semantics at 4648594c. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V4648594c.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty markHeld_empty)
open scoped ProdAlg
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev E : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := R
  part q := q
  move _ _ _ _ _ _ := False

abbrev old := SSA.SC.Pool.LibSt.start S Unit (emp : R) (emp : R)
abbrev x := SSA.V2a3fbcd1.SC.Pool.LzSt.start S Unit (emp : R) old {0}
abbrev Rs (_ : Unit) (_ : R) (_ : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit) := False
abbrev L := Env.lazyOf M sem E {0} Rs
abbrev q : L.Q := Sum.inl x

abbrev Q : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev done : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit := Tree.ret ()
abbrev initial := Cfg.one Tbl.nil 0 (newlockN Q fun a => destroyN a done) (emp : R) none
abbrev lockTable := (Tbl.nil : Tbl ℕ (Heap ℕ) (Std.Fml ℕ)).lkIns 1 (Q, .free emp)
abbrev key := cell (Heap ℕ) 1 (LCell.full false Q)
abbrev created := Cfg.one lockTable 0 (destroyN 1 done) key none
abbrev released := Cfg.one Tbl.nil 0 done (emp : R) none
abbrev noneMade : BkGh ℕ := ⟨∅⟩
abbrev madeLock : BkGh ℕ := ⟨{1}⟩

private theorem part : L.part q = emp := by
  change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ (emp : R)) = emp
  rw [Finset.sdiff_empty, stripTok_empty, markHeld_empty]

private theorem create : Step M sem initial (L.part q) 0 {1} {1} created := by
  have act : TAct sem Tbl.nil (emp : R) (.newlock 1 Q emp) lockTable key :=
    TAct.newlock 1 Q emp (Std.thr_preciseD16 Q) rfl (Std.Body.mem_sem_emp.mpr rfl)
      (join_emp emp) (join_comm (join_emp key))
  have h := Step.newlock (M := M) (g := L.part q) (σ := initial)
    (FMap.val_single_self 0 _) act
  unfold initial Cfg.one at h
  rw [one_setThr] at h
  exact h

private theorem destroy : Step M sem created (L.part q) 0 ∅ ∅ released := by
  have act : TAct sem lockTable key (.destroy 1 emp) (lockTable.lkDel 1) emp :=
    TAct.destroy 1 Q emp (join_comm (join_emp key)) (FMap.val_insert_self _ _ _) (join_emp emp)
  have h := Step.destroy (M := M) (g := L.part q) (σ := created) (FMap.val_single_self 0 _) act
  have he : lockTable.lkDel 1 = Tbl.nil := Tbl.lkDel_lkIns (T := Tbl.nil) (ℓ := 1) rfl _
  unfold created Cfg.one at h
  rw [one_setThr, he, NomSepAlg.supp_emp] at h
  exact h

/-- Creating a lock and destroying it leaves its name in the ghost. The
running thread and lazy observer start with empty resources. -/
theorem lockHistory :
    FitsAt sem initial (L.part q) emp ∧
    BkStep M sem L (({0}, initial, q), noneMade) (({0, 1}, created, q), madeLock) ∧
    ∃ D, {0, 1} ⊆ D ∧ BkStep M sem L (({0, 1}, created, q), madeLock) ((D, released, q), madeLock) ∧
      FitsAt sem released (L.part q) emp := by
  have start : FitsAt sem initial (L.part q) emp := by rw [part]; exact fitsAt_one (join_emp emp)
  have finish : FitsAt sem released (L.part q) emp := by rw [part]; exact fitsAt_one (join_emp emp)
  have e : (emp : R).1 = (emp : Heap ℕ) := rfl
  have fresh : Disjoint ({1} : Finset ℕ) ({0} ∪ supp (emp : R).1) := by
    rw [e, NomSepAlg.supp_emp]
    decide
  have h := BkStep.mk (L := L) (q := q) (D := {0}) (gh := noneMade) start create fresh
  have names : noneMade.made ((created.lk.dom ∪ created.th.dom) \ (initial.lk.dom ∪ initial.th.dom)) =
      madeLock := by
    change (⟨∅ ∪ ((insert 1 ∅ ∪ ∅) \ (∅ ∪ ∅))⟩ : BkGh ℕ) = ⟨{1}⟩
    simp
  rw [names, e, NomSepAlg.supp_emp, Finset.union_empty, Finset.singleton_union] at h
  obtain ⟨z, fit⟩ := create.fits ⟨_, start⟩
  have k := BkStep.mk (L := L) (q := q) (D := {0, 1}) (gh := madeLock)
    fit destroy (Finset.disjoint_empty_left _)
  have gone : (released.lk.dom ∪ released.th.dom) \ (created.lk.dom ∪ created.th.dom) = ∅ := by
    change (∅ ∪ (∅ : Finset ℕ)) \ _ = ∅
    simp
  rw [gone, BkGh.made_empty, Finset.union_empty] at k
  exact ⟨start, h, _, Finset.subset_union_left, k, finish⟩

abbrev owns (h : Heap ℕ) := h.dom

/-- At the reached endpoint the new source invariant holds. No choice of
roots for the same historical ghost can satisfy the old inclusion. -/
theorem afterDestroy {D : Finset ℕ} (hD : {0, 1} ⊆ D) :
    BackInvAt M sem E owns {0} Rs ((D, released, q), madeLock) ∧
    ∀ gh : SSA.V2a3fbcd1.SC.Pool.BkGh ℕ, gh.Pc = madeLock.Pc →
      ¬ SSA.V35c1ddb8.SC.Pool.BackInv sem owns {0} gh D released x emp emp := by
  constructor
  · have prod : BigJoin (old.pool.part emp) old.pool.slots emp := by
      apply SSA.V35c1ddb8.BigJoin.of_all_emp
      intro i hi
      simp [Cfg.slots, old, LibSt.start, Tbl.nil] at hi
      rcases hi with rfl | rfl <;> rfl
    have se : Supports (↑({0} : Finset ℕ) : Set ℕ) (emp : R) := fun π _ => NomSepAlg.smul_emp π
    have si : Supports (↑({0} : Finset ℕ) : Set ℕ) old.pool := Cfg.supports_iff.mpr
      ⟨Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩, FMap.supports_empty,
        FMap.supports_empty, se, FMap.supports_empty⟩
    have so : Supports (↑({0} : Finset ℕ) : Set ℕ) old := SSA.SC.Pool.LibSt.supports_iff.mpr
      ⟨si, se, se, Finset.empty_subset _, Finset.empty_subset _⟩
    have sd : Supports (↑({0} : Finset ℕ) : Set ℕ) done := by
      intro π _
      rw [done, Tree.smul_ret]
    have sp : Supports (↑({0} : Finset ℕ) : Set ℕ) released := Cfg.supports_iff.mpr
      ⟨Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩,
        FMap.supports_single (by simp) (supports_pair sd se), FMap.supports_empty, se, FMap.supports_empty⟩
    change BackInv sem owns {0} madeLock D released x (SSA.SC.Pool.stripTok ∅ (emp : R)) emp
    rw [stripTok_empty]
    refine' { prodOk := prod, libProd := prod,
              libFix := ⟨{0}, subset_rfl, so, subset_rfl, Finset.disjoint_empty_right _⟩,
              seenPool := si, seenProd := se, seenEnv := so,
              seenD := (show {0} ⊆ ({0, 1} : Finset ℕ) by decide).trans hD,
              pcD := (show {1} ⊆ ({0, 1} : Finset ℕ) by decide).trans hD,
              conf := ⟨{0}, sp, by decide⟩, libConf := ⟨{0}, si, se, by decide⟩, .. }
    all_goals simp [x, old, released, SSA.V2a3fbcd1.SC.Pool.LzSt.start, LibSt.start, Cfg.one,
      tkn, Tbl.nil, part_emp, tokOne, FMap.empty]
  · intro gh eq hi
    have bad := hi.pcIn (show 1 ∈ gh.Pc by rw [eq]; decide)
    exact Finset.notMem_empty 1 bad

end
end SSA.V4648594c.SC.Pool.Examples
