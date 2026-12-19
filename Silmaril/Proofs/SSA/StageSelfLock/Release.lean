module

public import Silmaril.SSA.StageSelfLock.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdMove.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStep.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Comparison.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdMove.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdStep.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KClose.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms
import Silmaril.Proofs.SSA.StageSelfLock.Laws
import Silmaril.Proofs.SSA.StageSelfLock.Moves
import Silmaril.Proofs.SSA.StageSelfLock.Prefix
import Silmaril.Proofs.SSA.StageSelfLock.Transfer

/-! Match the real release, exhibit exposure and refute historical preservation.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.StageSelfLock.Proofs
open Nom Pool SepAlg V76b54c82.SC.Pool
open scoped Pointwise ProdAlg
open V2a3fbcd1.SC.Pool (LzSt bdPerm OwnKind)
open Ve2a996fe.SC.Pool.LzSt (shown)
open V35c1ddb8.SC.Pool (BackTbl)
open Vc314fd3e.SC.Pool (RoundPool)
open Vcf4d4394.SC.Pool (RawChain slotOwn)
open V4648594c.SC.Pool (BkGh)

open V7f394f5c.SC.Pool (CpReason)
attribute [local instance] partSA

theorem lock2 : x2.pool.lk.val 0 = some (0, .free (qr false)) := rfl

theorem onlyLock {n : ℕ} {e : ℕ × LockE P} (h : x2.pool.lk.val n = some e) :
    n = 0 ∧ e = (0, .free (qr false)) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨rfl, Option.some.inj (h.symm.trans lock2)⟩
  · have : x2.pool.lk.val n = none := FMap.val_single_of_ne hn _
    rw [this] at h
    cases h

theorem exposed :
    BigJoin (σ2.part (Lib.part x2.env)) (σ2.slots.filter fun i => slotOwn i) (half false) := by
  have h : (σ2.slots.filter fun i => slotOwn i) = {.rest, .env} := by
    rw [slots2]
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, test⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · cases test
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), rfl⟩
  rw [h]
  exact bjE _ _ rfl rfl

theorem outerLock : 0 ∈ x2.pool.lk.dom \ x2.priv := by
  change 0 ∈ ({0} : Finset ℕ) \ ∅
  simp

theorem unheld (e : ℕ × LockE P) (h : x2.pool.lk.val 0 = some e) : e.2.isHeld = false := by
  rw [(onlyLock h).2]; rfl

theorem failed : ¬ NoExp sem σ2 (Lib.part x2.env) [] x2 := by
  intro h
  apply h _ _ _ exposed RawChain.nil 0 outerLock unheld
  change 0 ∈ ∅ ∪ {0} ∪ (∅ : Finset ℕ)
  simp

theorem failedCell : ¬ V7f394f5c.SC.Pool.NoExp sem σ2 (Lib.part x2.env) [] x2 := by
  intro h
  exact h _ _ _ exposed RawChain.nil 0 outerLock unheld (Finset.mem_singleton_self _)

theorem failsInv : ¬ oldInv σ3 q2 σ2 x2 := by
  rintro ⟨t, ot, u, Ls, at2⟩
  exact failed at2.i4k

theorem rank_zero : V7f394f5c.SC.Pool.CpShR x2.pool x2.priv (Lib.part x2.env) (fun _ => 0) := by
  intro n φ r h _
  obtain ⟨rfl, _⟩ := onlyLock h
  refine ⟨.thr 1, ?_, by simp, (by intro k f p e; cases e), rfl⟩
  change Slot.thr 1 ∈ (done freed).slots
  rw [slotsFree]
  simp

theorem ranked : V7f394f5c.SC.Pool.ShClause x2.pool x2.priv (Lib.part x2.env) := ⟨_, rank_zero⟩

theorem noReason {ℓ : ℕ} : ¬ CpReason x2.pool.lk x2.priv (x2.wait ∪ x2.env.free) ℓ := by
  intro h
  induction h with
  | name _ _ nd =>
    apply nd
    change Disjoint _ (∅ ∪ ∅ : Finset ℕ)
    rw [Finset.union_empty]
    exact emptyR _
  | cell _ _ _ _ ih => exact ih

theorem rejected :
    ¬ V7f394f5c.SC.Pool.FwdAt M sem E Heap.dom D Rs F τ (Tree.go body)
      1 [] gh x2 (real σ3 q2) (lazyS σ2 x2) :=
  fun h => noReason (h.dirty _ _ _ lock2 (Finset.notMem_empty _))

theorem kind : OwnKind live ∅ 1 held emp :=
  OwnKind.deferRel (ℓ := 0) (R := 0) (κ := fun _ => Tree.ret ()) (p := half true)
    rfl (Finset.notMem_empty _) rfl

theorem kindSupports (B : Finset ℕ) (h : Supports (↑B : Set ℕ) live) :
    Supports (↑B : Set ℕ) held ∧ supp (𝔸 := ℕ) (emp : P) ⊆ B := by
  have hp := (Cfg.supports_thr h (t := 1) (c := releasing) (p := half true) rfl).2.2
  have hc : Supports (↑B : Set ℕ) (half true).2.2.1 :=
    fun π hπ => congrArg (fun p : P => p.2.2.1) (supports_iff_supp.mpr hp π hπ)
  exact ⟨sHeld (FMap.dom_subset_of_supports hc (Finset.mem_singleton_self _)),
    supp_subset (fun π _ => NomSepAlg.smul_emp π)⟩

theorem nonAct (k : S.Kind) (v : S.Arg k) (κ : (thrSigF ℕ ℕ S).R ⟨.inl k, v⟩ → T Unit) (p : P) :
    live.pool.val 1 ≠ some (Tree.node ⟨.inl k, v⟩ κ, p) := by
  intro h
  have he : releasing = Tree.node ⟨.inl k, v⟩ κ := (Prod.mk.inj (Option.some.inj h)).1
  have e := Tree.node_act_inj he
  cases e

theorem shown2 : shown x2 = allC true := by
  have hc : (shown x2).2.2.1 = (allC true).2.2.1 := by
    apply FMap.ext_val
    funext k
    by_cases h : k = 0
    · subst k
      rw [Ve2a996fe.SC.Pool.LzSt.shown_cell x2 lock2 rfl (Finset.notMem_empty _)]
      rfl
    · rw [Ve2a996fe.SC.Pool.LzSt.shown_cell_out x2
        (by change k ∉ ({0} : Finset ℕ); simpa) (Finset.notMem_empty _)]
      exact (FMap.val_single_of_ne h _).trans (FMap.val_single_of_ne h _).symm
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hc ?_)) <;>
    unfold shown <;> rw [show x2.priv = ∅ by rfl, SC.Pool.stripTok_empty] <;> rfl

theorem tbl2 : BackTbl (bdPerm []) ∅ σ2 x2 ((done Tbl.nil).withTbl freed) := by
  change BackTbl 1 _ _ _ _
  constructor
  · intro k
    rw [one_smul]
    by_cases h : k = 0
    · subst k
      rw [lock2]
      rfl
    · have hn : x2.pool.lk.val k = none := FMap.val_single_of_ne h _
      rw [hn]
      change freed.lk.val k = if k ∈ ∅ ∨ k ∈ (∅ : Finset ℕ) then none else held.lk.val k
      rw [show held.lk.val k = none from FMap.val_single_of_ne h _]
      exact hn
  · intro k
    rw [one_smul]
    rw [ite_eq_right (show k ∉ x2.pool.th.dom from Finset.notMem_empty _)]
    change none = if k ∈ ∅ ∨ k ∈ (∅ : Finset ℕ) then none else none
    simp

theorem freeRound : RoundPool τ σ3 σ2 := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- The real release matches a deferred release. Its dirty-copy witness is the
deposited quarter itself. The share witness is the separate thread. -/
theorem matched : (sys M sem L).move (lazyS σ2 x1) false (lazyS σ2 x2) ∧ oldAt σ3 q2 σ2 x2 := by
  have h := ftf_fwdAt_own fh (θ := 1) (pre := []) (x := x1) (x' := x2)
    (q := q1) (q' := q2) (σr := σ2) (σr' := σ3) (σl := σ2) (s₁ := 1)
    (B' := ∅) (N' := ∅) (zl := allC true) (k' := emp) (r' := emp) (g₁' := allC false)
    middle.previous fit2 rmRel mvRel ⟨_, fit3⟩ (emptyL _) (by rw [shown1]; exact fit2)
    kind lRel nonAct (join_emp _) (join_emp _) prod2L kindSupports
    (by simp only [Finset.union_empty]; rfl) (shown2.trans shown1.symm)
    (by simp) (Finset.empty_subset _) (emptyL _) living residual rfl rfl rfl
    D (by rw [seenFull]) (sNone sFree) sq2 (by rw [seenFull]; exact fun _ h => h)
    (by rw [one_smul]; exact freeRound) (proph _ _)
    (by rw [one_smul]; exact backOne freed rfl _ _ _)
    (by rw [one_smul, one_smul]; exact tbl2) rfl
    (by
      intro n φ p hl _
      obtain ⟨rfl, he⟩ := onlyLock hl
      cases he
      exact Or.inr ⟨0, 0, qr false, Finset.mem_singleton_self _, Finset.notMem_empty _, lock2⟩)
    (Finset.empty_subset _) ranked.previous prod2R (emptyR _)
  rwa [seenFull] at h

theorem hyp : S4Hyp M sem E Heap.dom D Rs F Jr J J D body body id :=
  ⟨fh, pe, V77bedd6d.SC.Pool.givenChainOk,
    (fun e _ g rs f jr => ⟨fwdStepOk e Heap.dom g rs f τ (Tree.go body) jr,
      fwdMoveOk e Heap.dom g rs f τ (Tree.go body) jr⟩), uh, refineBody, fun _ _ _ _ h => h⟩

theorem heldOnly : AllHeld held := by
  intro k e h
  by_cases hk : k = 0
  · subst k
    have : e = (0, .held) := Option.some.inj h.symm
    rw [this]
    rfl
  · rw [show held.lk.val k = none from FMap.val_single_of_ne hk _] at h
    cases h

theorem before : oldInv σ2 q1 σ2 x1 :=
  previous_of_held middle.toFwdAtW prefixInv rfl heldOnly

theorem realCont : (sys M sem R).move (real σ1 q0) false (real σ2 q1) := by
  have h : (sys M sem R).move (real σ1 q0) false
      (D ∪ ∅ ∪ supp (𝔸 := ℕ) (allC true).1, σ2, q1) :=
    .mk fit1 rmCont mvCont ⟨_, fit2⟩ (emptyL _)
  rwa [seenFull] at h

theorem realRel : (sys M sem R).move (real σ2 q1) false (real σ3 q2) := by
  have h : (sys M sem R).move (real σ2 q1) false
      (D ∪ ∅ ∪ supp (𝔸 := ℕ) (allC true).1, σ3, q2) :=
    .mk fit2 rmRel mvRel ⟨_, fit3⟩ (emptyL _)
  rwa [seenFull] at h

theorem emptyOut (s : ℕ) (z : Z) (p : P) (h : σ2.out.val s = some (z, p)) : Jr z p := by
  cases h

/-- Apply the universal endpoint test with an empty move suffix and unchanged indices. -/
theorem not_move : ¬ S4MoveOk M sem E Heap.dom D Rs F Jr J J D body body id := by
  intro h
  have mv := h hyp
  have k := (mv 1 [] gh x1 D σ2 σ3 q1 q2 ∅ ∅ rel (allC true) (lazyS σ2 x1) false
    middle.previous before fit2 rmRel mvRel ⟨_, fit3⟩ (emptyL _) emptyOut rfl
    (fun _ => residual) (fun _ => rfl)).2.2.2 1 [] gh x2 _ _ matched.1 .refl
      (fun _ _ _ => rfl) PreLink.refl
  rw [seenFull] at k
  exact failsInv (k matched.2)

theorem not_keep : ¬ S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
  fun k => not_move (fun h => (k h.fwd h.pe h.gc h.s3 h.unif h.prem h.jr).2.2)

theorem reached :
    (sys M sem R).Reach (real σ0 q0) (real σ2 q1) ∧
    (sys M sem L).Reach (lazyS σ0 x0) (lazyS σ2 x1) :=
  ⟨(Sys.Reach.step rmRet).trans (Sys.Reach.move realCont),
   (Sys.Reach.step lmRet).trans (Sys.Reach.move lmCont)⟩

theorem revisedWeak : V7f394f5c.SC.Pool.FwdAtW M sem E Heap.dom D Rs F τ (Tree.go body)
      1 [] gh x2 (real σ3 q2) (lazyS σ2 x2) := by
  have h := matched.2.toFwdAtW
  exact ⟨h.fixG, h.names, h.restOut, h.gKnown, h.st, h.env, h.round, h.proph, h.every, h.preFst, h.rest,
    h.tbl, h.restTbl, h.prodR, h.phase, h.libFree, h.tkFree, h.gFree, h.keyFree, h.slotFree, h.privTk,
    h.freeSeen, h.freeWait, h.pcFreeL, h.slotPriv, h.privLk, h.privTh, h.cpHeld, h.thPriv, ranked,
    h.loose, h.knownL, h.knownR, h.fitL, h.fitR⟩

theorem differentMatch :
    ∃ (θ : FinPerm ℕ) (pre : List (ℕ × ℕ)) (gh' : BkGh ℕ) (x' : X)
      (s l' : Finset ℕ × C Z × L.Q),
      (sys M sem L).move (lazyS σ2 x1) false s ∧
      Relation.ReflTransGen (fun a b => (sys M sem L).move a false b) s l' ∧
      V7f394f5c.SC.Pool.FwdAt M sem E Heap.dom D Rs F τ (Tree.go body) θ pre gh' x' (real σ3 q2) l' ∧
      V7f394f5c.SC.Pool.S4Inv M sem E Heap.dom D Rs F Jr J body body id D θ pre x' (real σ3 q2) l' ∧
      l' ≠ lazyS σ2 x2 := by
  have keep : V7f394f5c.SC.Pool.S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
    V7f394f5c.SC.Pool.s4KeepOk
  have mv := (keep fh pe hyp.gc
    (fun e _ g rs f jr => ⟨V7f394f5c.SC.Pool.fwdStepOk e Heap.dom g rs f τ (Tree.go body) jr,
      V7f394f5c.SC.Pool.fwdMoveOk e Heap.dom g rs f τ (Tree.go body) jr⟩)
    uh refineBody hyp.jr).2.2
  obtain ⟨henv, hout, hstop, post⟩ := mv 1 [] gh x1 D σ2 σ3 q1 q2 ∅ ∅ rel (allC true)
    (lazyS σ2 x1) false middle prefixInv fit2 rmRel mvRel ⟨_, fit3⟩ (emptyL _)
    emptyOut rfl (fun _ => residual) (fun _ => rfl)
  have matchR := V7f394f5c.SC.Pool.fwdMoveOk E Heap.dom D Rs F τ (Tree.go body) Jr fh
    1 [] gh x1 D σ2 σ3 q1 q2 ∅ ∅ rel (allC true) (lazyS σ2 x1) false middle fit2 rmRel
    mvRel ⟨_, fit3⟩ (emptyL _) henv hout hstop emptyOut rfl
    (fun _ => residual) (fun _ => rfl)
  rw [seenFull] at post matchR
  obtain ⟨θ, pre, gh', x', s, l', first, link, rest, agree, fwd, mrec⟩ := matchR
  refine ⟨θ, pre, gh', x', s, l', first, ?_, fwd,
    post θ pre gh' x' s l' first link rest agree mrec fwd, ?_⟩
  · exact Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ rest
  · rintro rfl
    have eq : x2 = x' := Sum.inl.inj fwd.st
    subst x'
    exact noReason (fwd.dirty _ _ _ lock2 (Finset.notMem_empty _))

theorem before_release :
    (oldAt σ2 q1 σ2 x1 ∧ oldInv σ2 q1 σ2 x1) ∧
    (newAt σ2 q1 σ2 x1 ∧ newInv σ2 q1 σ2 x1) :=
  ⟨⟨middle.previous, before⟩, ⟨middle, prefixInv⟩⟩

end SSA.StageSelfLock.Proofs
