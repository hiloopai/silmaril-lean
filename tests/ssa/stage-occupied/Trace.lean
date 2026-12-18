module

import Silmaril.SSA.StageOccupied.Thms
import all tests.ssa.«stage-occupied».Heap
import Silmaril.SSA.StageForward.Entry.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Occupied marked moves on Neel Krishnaswami's standard SC heap.
The body returns its input as feedback. The lower observer can change
its heap at address 0, and cannot collect any result. -/
namespace SSA.Pool.StageOccupied.Example
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D S M R Y J J₀ Code)
open SSA.Pool.StageForward.Client (C one YN zero inside fit)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open StageForward (RealSt LazySt)
open StagePrefix (flagged)
abbrev σ := one (c 0)
abbrev pending := (σ.dropThr 0).putOut 0 (.inr 0) emp
abbrev cleared := (pending.dropOut 0).dropTok 0
abbrev u (a : C YN) (r : C Y) (w : Heap ℕ) : RealSt S E ℕ := (D, a, (r, piece w, old w))
abbrev u₀ := u σ (cfg0 S Y) emp
abbrev u₁ := u pending (cfg0 S Y) emp
abbrev after (w : Heap ℕ) := u cleared full w
abbrev x := LzSt.start S Y (emp : R) (old emp) D
abbrev l₀ : LazySt S E ℕ := (D, one (Tree.bind (c 0) (Tree.rmap id)), .inl x)
abbrev V := sys M Std.Fml.sem (P.gate fun _ => False)
abbrev T := sys M Std.Fml.sem (L.gate fun _ => False)

theorem occ : full.pool ≠ FMap.empty := by
  intro eq
  have v : full.pool.val 0 = some (Tree.dagger c 0, emp) := FMap.val_single_self _ _
  rw [eq] at v
  cases v

theorem resumed :
    ((cfg0 S Y : C Y).setThr 0 (Tree.go c (.inr 0)) emp).putTok 0 none = full := by
  change ((cfg0 S Y : C Y).setThr 0 (Tree.dagger c 0) emp).dropTok 0 = _
  rw [Cfg.dropTok_of_none (by rfl)]
  rfl

theorem noOut : cleared.out = FMap.empty := by
  apply FMap.ext_val; funext t
  by_cases h : t = 0
  · subst t; exact FMap.val_erase_self _ _
  · change (pending.out.erase 0).val t = _
    rw [FMap.val_erase_of_ne _ h]
    exact FMap.val_insert_of_ne _ h _

theorem pendingFit : FitsAt Std.Fml.sem pending emp emp := by
  refine ⟨?_, (fit (c 0)).agree, (fit (c 0)).good, Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  unfold pending σ one Cfg.slots Cfg.putOut Cfg.dropThr Cfg.one Tbl.nil tokOne at hi
  simp at hi
  rcases hi with rfl | rfl | rfl <;> rfl

theorem cleared0 : FitsAt Std.Fml.sem cleared emp emp := by
  refine ⟨?_, pendingFit.agree, pendingFit.good, Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  unfold cleared pending σ one Cfg.slots Cfg.dropTok Cfg.dropOut Cfg.putOut Cfg.dropThr Cfg.one Tbl.nil tokOne at hi
  simp at hi
  rcases hi with rfl | rfl <;> rfl

theorem clearFit (w) : FitsAt Std.Fml.sem cleared (piece w) (piece w) := by
  obtain ⟨r, fr, j⟩ := Cfg.take_env cleared0.prod
  have e : r = emp := join_func (join_comm (join_emp _)) j
  subst r
  refine ⟨?_, ⟨cleared0.agree.hdls, cleared0.agree.cells, cleared0.agree.runs,
    cleared0.agree.stopped⟩, cleared0.good, cleared0.out⟩
  rw [Cfg.part_env (g := emp)]
  exact BigJoin.replace Cfg.env_mem_slots fr (join_emp _)

theorem fullFit (w) : FitsAt Std.Fml.sem full (piece w) (piece w) :=
  fitsAt_one (join_comm (join_emp w))

theorem lower (w v : Heap ℕ) (hv : v = emp ∨ v = cell) :
    BsEnv Std.Fml.sem E ((old w).pool, (old w).prod, (old w).env) ∅ ∅ .quiet true
      ((old v).pool, (old v).prod, (old v).env) :=
  .env ⟨rfl, rfl, rfl, rfl, hv⟩ (fun _ h => nomatch h) rfl (bigJoin_cfg0 _)

theorem side (w v : Heap ℕ) (hv : v = emp ∨ v = cell) :
    BsEnv Std.Fml.sem watch (after w).2.2 ∅ ∅ .quiet true (after v).2.2 := by
  refine .env (.inr ⟨lower w v hv, rfl, rfl⟩) (fun _ h => nomatch h) ?_ ?_
  · change (watch.part (old v)).2 = (watch.part (old w)).2
    rw [part, part]
  · change BigJoin (full.part (watch.part (old v))) full.slots (piece v)
    rw [part]; exact (fullFit v).prod

theorem reservation (w : Heap ℕ) (hw : w = emp ∨ w = cell) : D ∪ ∅ ∪ supp w = D := by
  rw [Finset.union_empty, Finset.union_eq_left]
  rcases hw with rfl|rfl
  · rw [supp_emp]; exact Finset.empty_subset _
  · exact supp_subset cell_sup

theorem changeHeap (w v : Heap ℕ) (hw : w = emp ∨ w = cell) (hv : v = emp ∨ v = cell) :
    (sys M Std.Fml.sem P).move (after w) true (after v) := by
  have m : (sys M Std.Fml.sem P).move (after w) true (D ∪ ∅ ∪ supp w, cleared, (after v).2.2) :=
    EMove.mk (q := (after w).2.2) (part := P.part) (q' := (after v).2.2)
      (clearFit w) (.inr ⟨_, .quiet, side w v hv⟩) (.quiet rfl)
      ⟨_, clearFit v⟩ (Finset.disjoint_empty_left _)
  rwa [reservation _ hw] at m

theorem mark : (sys M Std.Fml.sem P).move u₀ true u₀ := by
  have obs : P.move u₀.2.2 ∅ ∅ .quiet true u₀.2.2 := by
    refine .inr ⟨_, .quiet, .env (.inr ⟨lower emp emp (.inl rfl), rfl, rfl⟩) (fun _ h => nomatch h) rfl ?_⟩
    change BigJoin ((cfg0 S Y : C Y).part (watch.part (old emp))) _ _
    rw [part]; exact bigJoin_cfg0 _
  have h : (sys M Std.Fml.sem P).move u₀ true (D ∪ ∅ ∪ supp (emp : Heap ℕ), σ, u₀.2.2) :=
    EMove.mk (part := P.part) (q := u₀.2.2) (q' := u₀.2.2) (fit _) obs (.quiet rfl)
      ⟨_, fit _⟩ (Finset.disjoint_empty_left _)
  rwa [reservation _ (.inl rfl)] at h

theorem returns : (sys M Std.Fml.sem P).step u₀ u₁ := by
  have h : (sys M Std.Fml.sem P).step u₀ (D ∪ ∅ ∪ supp (emp : Heap ℕ), pending, u₁.2.2) :=
    EStep.mk (part := P.part) (q := u₀.2.2) (M := M) (fit _)
      (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  rwa [reservation _ (.inl rfl)] at h

theorem collectObs : P.move u₁.2.2 ∅ ∅ (.cont 0 (.inr 0) emp none) false (after emp).2.2 := by
  refine .inl ⟨?_, Bool.false_ne_true⟩
  change RsThr M Std.Fml.sem watch (Tree.go c) (cfg0 S Y, emp, old emp) ∅ ∅
    (.cont 0 (.inr 0) emp none) (full, emp, old emp)
  rw [← resumed]
  refine .resume (Finset.notMem_empty _) (Finset.notMem_empty _) ?_
  rw [resumed, part]; exact (fullFit emp).prod

theorem collectMv : Move Std.Fml.sem pending emp (.cont 0 (.inr 0) emp none) cleared emp :=
  .cont (FMap.val_insert_self _ _ _) (join_emp _) (join_emp _)

theorem takes : (sys M Std.Fml.sem P).move u₁ false (after emp) := by
  have h : (sys M Std.Fml.sem P).move u₁ false (D ∪ ∅ ∪ supp (emp : Heap ℕ), cleared, (after emp).2.2) :=
    EMove.mk (part := P.part) (q := u₁.2.2) (q' := (after emp).2.2) pendingFit collectObs collectMv
      ⟨_, cleared0⟩ (Finset.disjoint_empty_left _)
  rwa [reservation _ (.inl rfl)] at h

theorem path : V.move (flagged u₀ false) true (flagged u₀ true) ∧
    V.step (flagged u₀ true) (flagged u₁ true) ∧
    V.move (flagged u₁ true) false (flagged (after emp) true) ∧
    V.move (flagged (after emp) true) true (flagged (after cell) true) := by
  refine ⟨(StagePrefix.gate_move_iff (b := false)).mpr ⟨mark, .inr (.inr ?_)⟩, ?_,
    (StagePrefix.gate_move_iff (b := true)).mpr ⟨takes, .inl rfl⟩,
    (StagePrefix.gate_move_iff (b := true)).mpr ⟨changeHeap _ _ (.inl rfl) (.inr rfl), .inl rfl⟩⟩
  · exact fun _ _ _ h => FMap.mem_dom_iff.mpr ⟨_, h⟩
  · have h : V.step (flagged u₀ true) (D ∪ ∅ ∪ supp (emp : Heap ℕ), pending, (u₁.2.2, true)) :=
      EStep.mk (part := (P.gate fun _ => False).part) (q := (u₀.2.2, true)) (M := M)
        (fit _) (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
    rwa [reservation _ (.inl rfl)] at h

end
end SSA.Pool.StageOccupied.Example
