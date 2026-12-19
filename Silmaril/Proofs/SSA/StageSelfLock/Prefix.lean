module

public import Silmaril.SSA.StageSelfLock.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackStart.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Comparison.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdMove.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStart.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStep.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KClose.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms
import Silmaril.Proofs.SSA.StageSelfLock.Laws
import Silmaril.Proofs.SSA.StageSelfLock.Moves

/-! Establish the revised invariant up to the release.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.StageSelfLock.Proofs
open Nom Pool SepAlg V76b54c82.SC.Pool
open scoped Pointwise ProdAlg
open V2a3fbcd1.SC.Pool (bdPerm BackPool)
open Ve2a996fe.SC.Pool.LzSt (shown)
open V35c1ddb8.SC.Pool (BackTbl)

open Ve2a996fe.SC.Pool (LzThr)
open V7f394f5c.SC.Pool (LzStepTo MvRec)
attribute [local instance] partSA

theorem emptyR (s : Finset ℕ) : Disjoint s ∅ := Finset.disjoint_empty_right _

theorem emptyL (s : Finset ℕ) : Disjoint ∅ s := Finset.disjoint_empty_left _

theorem subD : D ⊆ D := fun _ h => h

theorem confLib : ∃ s : Finset ℕ, Supports (↑s : Set ℕ) lib.pool ∧ Supports (↑s : Set ℕ) lib.env ∧
    Disjoint s lib.free := ⟨D, sNone sNil, fun _ _ => rfl, emptyR _⟩

theorem preStart (σ : C Z) (h : Supports (↑D : Set ℕ) σ) (fit : FitsAt sem σ (half false) (allC true)) :
    PreStart M sem E D Rs F D σ (half false) lib D where
  known := lazyKnown h sx0
  seen := ⟨subD, subD, slib, sh false⟩
  libProd := prod0
  conf := ⟨D, h, emptyR _⟩
  libConf := confLib
  outThr := fit.out.symm
  libThr := emptyL _
  libTok := by change Disjoint _ (∅ ∪ ∅ : Finset ℕ); simp
  libPrivThr := emptyL _
  libOld := ⟨(by change ∅ ∪ ∅ ⊆ (∅ : Finset ℕ); simp), emptyL _⟩
  tkFree := emptyR _
  gFree := emptyR _
  oldTok := fun _ _ => emptyR _
  apart := by change Disjoint _ (∅ ∪ ∅ ∪ ∅ : Finset ℕ); simp

theorem enter (σ : C Z) (h : Supports (↑D : Set ℕ) σ) (fit : FitsAt sem σ (half false) (allC true)) :
    newAt σ q0 σ x0 :=
  V7f394f5c.SC.Pool.fwdStartOk E Heap.dom D Rs F τ (Tree.go body) D σ σ (half false) lib D
    (roundId σ) rfl (preStart σ h fit) (lazyKnown h sx0) confLib (emptyR _) (emptyR _) (emptyR _)
    (fun _ _ => emptyR _) (Finset.empty_subset D) ⟨_, fit⟩ rfl ⟨rN, h, sq0⟩

theorem stage : V79f482db.SC.Pool.StageOk M sem (E := E) J D D body body id D σ0 (half false) lib :=
  ⟨subD, subD, ⟨held, 1, startA, half true, none, rfl, rfl, (by intro π _; rw [Tree.smul_ret]; rfl),
    a1, fun _ => rfl, ⟨D, s0, emptyR _⟩⟩, ⟨_, fit0⟩⟩

theorem safe : V2a3fbcd1.SC.Pool.SafeActs M σ0 := by
  intro t k v κ p h
  by_cases eq : t = 1
  · subst t
    have h' : (Tree.ret nextZ : T Z) = Tree.node ⟨.inl k, v⟩ κ :=
      (Prod.mk.inj (Option.some.inj h)).1
    exact (Tree.ret_ne_node _ _ _ h').elim
  · rw [show σ0.pool.val t = none from FMap.val_single_of_ne eq _] at h
    cases h

theorem back : Ve2a996fe.SC.Pool.BackStart M sem E Heap.dom D Rs F D σ2 x1 where
  tbl := rfl
  rout := rfl
  priv := rfl
  bound := rfl
  park := rfl
  known := lazyKnown s2 sx1
  fit := by rw [shown1]; exact ⟨_, fit2⟩
  prodOk := prod1
  libProd := prod0
  libFix := ⟨D, subD, slib, subD, emptyR _⟩
  seenPool := slive
  seenWait := Finset.empty_subset _
  conf := ⟨D, s2, by change Disjoint _ (∅ ∪ ∅ : Finset ℕ); simp⟩
  libConf := ⟨D, sNone sNil, fun _ _ => rfl, by change Disjoint _ (∅ ∪ ∅ : Finset ℕ); simp⟩
  noOwn := emptyR _
  shWait := emptyR _
  restThr := by change Disjoint _ (∅ ∪ ∅ : Finset ℕ); simp
  libThr := emptyL _
  libTok := emptyL _
  libPrivThr := emptyL _
  libOld := (preStart σ0 s0 fit0).libOld
  tkFree := emptyR _
  gFree := emptyR _
  oldTok := fun _ _ => emptyR _

theorem hasOne (tb : Tb) (c : T Unit) (p : P) : (Cfg.one tb 1 c p none).pool ≠ FMap.empty := by
  intro h
  have eq := congrArg (fun m => m.val 1) h
  cases eq

theorem living : q1.1.pool ≠ FMap.empty := hasOne _ _ _

theorem residual : q2.1.pool ≠ FMap.empty := hasOne _ _ _

theorem backOne (tb : Tb) (ht : tb.th = FMap.empty) (c : T Unit) (p g : P) :
    BackPool (bdPerm []) σ2 (clean (Cfg.one tb 1 c p none) g) (Cfg.one Tbl.nil 1 c p none) := by
  change BackPool 1 _ _ _
  constructor
  · rw [one_smul]; rfl
  · rw [one_smul]; rfl
  · rw [one_smul]; rfl
  · refine ⟨emp, emp, join_emp _, ?_, ?_⟩
    · change BigJoin _ (tb.th.dom.filter _) _
      rw [ht, FMap.dom_empty, Finset.filter_empty]
      exact BigJoin.empty
    · rw [one_smul]; exact join_emp _

theorem tbl1 : BackTbl (bdPerm []) ∅ σ2 x1 (live.withTbl held) := by
  change BackTbl 1 _ _ _ _
  constructor
  · intro k
    rw [one_smul]
    change held.lk.val k = if k ∈ ∅ ∨ k ∈ (∅ : Finset ℕ) then none else held.lk.val k
    simp
  · intro k
    rw [one_smul]
    rw [ite_eq_right (show k ∉ x1.pool.th.dom from Finset.notMem_empty _)]
    change none = if k ∈ ∅ ∨ k ∈ (∅ : Finset ℕ) then none else none
    simp

theorem middle : newAt σ2 q1 σ2 x1 where
  fixG := fun _ _ => rfl
  names := ⟨D, subD, s2, sq1, fun _ h => h⟩
  restOut := rfl
  gKnown := subD
  st := rfl
  env := (one_smul (FinPerm ℕ) lib).symm
  round := by rw [one_smul]; exact roundId _
  proph := proph _ _
  every := fun _ h => (Finset.notMem_empty _ h).elim
  preFst := .nil
  rest := by rw [one_smul]; exact backOne Tbl.nil rfl _ _ _
  tbl := by rw [one_smul, one_smul]; exact tbl1
  restTbl := rfl
  prodR := prod1
  phase := .inr ⟨living, rfl, V76b54c82.SC.Pool.BackStart.inv fh.back back⟩
  libFree := confLib
  tkFree := emptyR _
  gFree := emptyR _
  keyFree := emptyR _
  slotFree := fun _ _ => emptyR _
  privTk := emptyR _
  freeSeen := Finset.empty_subset _
  freeWait := emptyR _
  pcFreeL := fun _ => emptyR _
  slotPriv := fun _ _ => emptyR _
  privLk := fun _ _ _ _ _ _ => emptyR _
  privTh := fun _ _ _ _ => .inl (fun _ _ => emptyR _)
  cpHeld := by intro _ _ h; cases h
  thPriv := Finset.empty_subset _
  cpShare := ⟨fun _ => 0, by intro _ _ _ h; cases h⟩
  loose := fun _ _ _ _ _ _ _ _ => emptyR _
  knownL := lazyKnown s2 sx1
  knownR := ⟨rN, s2, sq1⟩
  fitL := back.fit
  fitR := ⟨_, fit2⟩
  dirty := by intro _ _ _ h; cases h

theorem contNames : cont.names ⊆ D := by
  exact Finset.union_subset (Finset.singleton_subset_iff.mpr a1) (Finset.union_subset
    (supp_subset (fun _ _ => rfl)) (Finset.union_subset (supp_subset (sh true)) (supp_subset (fun _ _ => rfl))))

theorem lzCont : LzThr M sem Lib D Rs x0 ∅ ∅ cont x1 := by
  have h := LzThr.resume (M := M) (sem := sem) (E := Lib) (G := D) (Rs := Rs)
    (σ₂ := noneC Tbl.nil) (g₁ := half false) (g₁' := allC true) (k := emp) (q := lib)
    (s := 1) (z := nextZ) (r := half true) (o := none) (u := releasing)
    (B := ∅) (V := ∅) (P := ∅) (sn := D) (bd := [])
    (Finset.notMem_empty _) (Finset.notMem_empty _) go_next.symm
    (fun _ hs _ => supports_mono (hs.trans (Finset.subset_union_left.trans Finset.subset_union_left)) su)
    (by rw [addLive]; exact prod1)
  rw [addLive, Finset.union_empty, Finset.union_empty,
    show D ∪ (MvLbl.cont 1 nextZ (half true) none).names = D from Finset.union_eq_left.mpr contNames] at h
  exact h

theorem lazyCont : L.move (Sum.inl x0) ∅ ∅ cont false (Sum.inl x1) :=
  ⟨.inl ⟨lzCont, by simp, emptyR _⟩, emptyR _, emptyR _, Finset.empty_subset _, by intros; contradiction⟩

theorem lmCont : (sys M sem L).move (lazyS σ1 x0) false (lazyS σ2 x1) := by
  have h : (sys M sem L).move (lazyS σ1 x0) false
      (D ∪ ∅ ∪ supp (𝔸 := ℕ) (allC true).1, σ2, Sum.inl x1) :=
    .mk (by change FitsAt sem σ1 (shown x0) _; rw [shown0]; exact fit1) lazyCont
      (by change Move sem σ1 (shown x0) cont σ2 (shown x1); rw [shown0, shown1]; exact mvCont)
      back.fit (emptyL _)
  rwa [seenFull] at h

theorem returned (s : ℕ) (z : Z) (p : P) (h : σ1.out.val s = some (z, p)) : Jr z p := by
  by_cases hs : s = 1
  · subst s
    have he : (nextZ, half true) = (z, p) := Option.some.inj h
    cases he
    rfl
  · rw [show σ1.out.val s = none from FMap.val_single_of_ne hs _] at h
    cases h

theorem nextLink : LzStepTo M sem E D Rs F ((1 : FinPerm ℕ) • σ2).toTbl x1.env.free x1.seen
    (lazyS σ1 x0) (lazyS σ2 x1) := by
  rw [one_smul]
  refine ⟨⟨cont, ?_, contNames, emptyR _⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  change Move sem σ1 (shown x0) cont σ2 (shown x1)
  rw [shown0, shown1]
  exact mvCont

theorem recordCont (ek : Prop) :
    MvRec M sem E F (Tree.go body) 1 [] x0 1 [] x1 (q0.1.pool = FMap.empty)
      D D q0 q1 ∅ ∅ cont false ek where
  link := PreLink.refl
  priv := Finset.empty_subset _
  thr := by
    intro a h
    have : a = 1 := Finset.mem_singleton.mp h
    subst a
    exact .inr (.inr ⟨_, _, _, rfl⟩)
  ownLk := by
    intro _ m e h
    change ((1 : FinPerm ℕ) • live).lk.val m = some e at h
    rw [one_smul] at h
    cases h
  ownTh := by
    intro _ m e h
    change ((1 : FinPerm ℕ) • live).th.val m = some e at h
    rw [one_smul] at h
    cases h

theorem prefixInv : newInv σ2 q1 σ2 x1 := by
  have keep : V7f394f5c.SC.Pool.S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
    V7f394f5c.SC.Pool.s4KeepOk
  obtain ⟨entry, step, move⟩ := keep fh pe V77bedd6d.SC.Pool.givenChainOk
    (fun e _ g rs f jr => ⟨V7f394f5c.SC.Pool.fwdStepOk e Heap.dom g rs f τ (Tree.go body) jr,
      V7f394f5c.SC.Pool.fwdMoveOk e Heap.dom g rs f τ (Tree.go body) jr⟩)
    uh refineBody (fun _ _ _ _ h => h)
  have i0 : newInv σ0 q0 σ0 x0 := entry D σ0 σ0 (half false) lib D (roundId σ0) rfl
    (preStart σ0 s0 fit0) (lazyKnown s0 sx0) confLib (emptyR _) (emptyR _) (emptyR _)
    (fun _ _ => emptyR _) (Finset.empty_subset D) ⟨_, fit0⟩ rfl ⟨rN, s0, sq0⟩ stage
  have h1 := enter σ1 s1 fit1
  have i1 : newInv σ1 q0 σ1 x0 := (step 1 [] gh x0 _ _ _ (enter σ0 s0 fit0) i0 rmRet safe
    (fun h => (h rfl).elim)).2 1 gh _ lmRet rfl (fun _ _ _ => rfl) h1
  have k := (move 1 [] gh x0 D σ1 σ2 q0 q1 ∅ ∅ cont (allC true) (lazyS σ1 x0) false
    h1 i1 fit1 rmCont mvCont ⟨_, fit2⟩ (emptyL _) returned rfl
    (fun _ => living) (fun _ => rfl)).2.2.2 1 [] gh x1 _ _ lmCont nextLink .refl
      (fun _ _ _ => rfl) (recordCont _)
  rw [seenFull] at k
  exact k middle

end SSA.StageSelfLock.Proofs
