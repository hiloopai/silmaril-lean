module

public import Silmaril.SSA.StageSelfLock.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4.Defs
import Silmaril.Proofs.SSA.StageSelfLock.Laws
import Silmaril.Proofs.SSA.StageSelfLock.Moves
import Silmaril.Proofs.SSA.StageSelfLock.Prefix
import Silmaril.Proofs.SSA.StageSelfLock.Transfer
import Silmaril.Proofs.SSA.StageSelfLock.Release

/-! Historical stage progress and a failure of preservation.

The released correction at `7f394f5c` proves guarded S4 preservation and standard
SC uniformity. It also implies the earlier existential `FwdRunOk` in full generality.
The closed negations below concern `76b54c82` and its universal endpoint test.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section

namespace SSA.StageSelfLock

universe u

section Transfer
open Nom SepAlg Pool V7f394f5c.SC.Pool
open V2a3fbcd1.SC.Pool (LzSt)
open SC.Pool (LibSt)
open V4648594c.SC.Pool (BkGh)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A']
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G sd : Finset 𝔸} {F : E.Q → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- No copied lock can be free when every real lock is held.
This suffices for the historical exclusion with any external part. -/
theorem noExp_of_held {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Vc314fd3e.SC.Pool.Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Ve2a996fe.SC.Pool.Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (held : AllHeld r.2.1.toTbl) (g : Part 𝔸 W Fml) :
    V76b54c82.SC.Pool.NoExp sem l.2.1 g pre x :=
  Proofs.noExp_of_held h held g

variable {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c)).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Ve2a996fe.SC.Pool.Env.lazyOf M sem E G Rs F).Q}

/-- Transfer the revised stage invariant at an empty real outbox with every real lock held.
All stored rounds then see the same table. No machine or program laws are needed. -/
theorem previous_of_held (hf : FwdAtW M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (hi : S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l)
    (out : r.2.1.out = FMap.empty) (held : AllHeld r.2.1.toTbl) :
    V76b54c82.SC.Pool.S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l :=
  Proofs.previous_of_held hf hi out held

/-- Historical run progress holds in full generality under its original guards.
The revised matching relation is an admissible strengthening of the historical one. -/
theorem historical_run {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} :
    V76b54c82.SC.Pool.FwdRunOk M sem E own G Rs F Jr J J' sd c c' τ :=
  Proofs.historical_run

end Transfer

open Nom Pool SepAlg V76b54c82.SC.Pool
open scoped Pointwise ProdAlg
open Vcf4d4394.SC.Pool (slotOwn)
open V4648594c.SC.Pool (BkGh)

open V7f394f5c.SC.Pool (CpReason)
attribute [local instance] partSA

/-- The formula denotes a singleton, even when its name is the lock name. -/
theorem precise (n : ℕ) : Precise sem n :=
  Proofs.pr n

/-- All seven historical global premises, including S3 for every observer. -/
theorem hypotheses : S4Hyp M sem E Heap.dom D Rs F Jr J J D body body id :=
  Proofs.hyp

/-- The one-thread entry fits and starts in the body invariant. -/
theorem initial_stage : V79f482db.SC.Pool.StageOk M sem (E := E) J D D body body id D σ0 (half false) lib :=
  Proofs.stage

/-- Return and resumption reach the displayed pair from the one-thread entry. -/
theorem reached :
    (sys M sem R).Reach (real σ0 q0) (real σ2 q1) ∧
    (sys M sem L).Reach (lazyS σ0 x0) (lazyS σ2 x1) :=
  Proofs.reached

/-- The pre-release state satisfies both strong forward relations and both stage invariants. -/
theorem before_release :
    (oldAt σ2 q1 σ2 x1 ∧ oldInv σ2 q1 σ2 x1) ∧
    (newAt σ2 q1 σ2 x1 ∧ newInv σ2 q1 σ2 x1) :=
  Proofs.before_release

/-- The real label releases the quarter. Both global products fit.
The returning rest thread is still present, and the two outboxes are empty. -/
theorem release_data :
    FitsAt sem σ2 q1.2.1 (allC true) ∧ R.move q1 ∅ ∅ rel false q2 ∧
    Move sem σ2 q1.2.1 rel σ3 q2.2.1 ∧ FitsAt sem σ3 q2.2.1 (allC false) ∧
    q2.1.pool ≠ FMap.empty ∧ q2.1.out = FMap.empty ∧ σ3.out = FMap.empty :=
  ⟨Proofs.fit2, Proofs.rmRel, Proofs.mvRel, Proofs.fit3, Proofs.residual, rfl, rfl⟩

/-- This release is one unmarked system move. -/
theorem real_move : (sys M sem R).move (real σ2 q1) false (real σ3 q2) :=
  Proofs.realRel

/-- The old strong relation holds after a single unmarked lazy move. -/
theorem old_match : (sys M sem L).move (lazyS σ2 x1) false (lazyS σ2 x2) ∧ oldAt σ3 q2 σ2 x2 :=
  Proofs.matched

/-- The new free copy carries its own cell. It is public and there are no dark names. -/
theorem self_copy :
    x2.pool.lk.val 0 = some (0, .free (qr false)) ∧
    0 ∈ (qr false).2.2.1.dom ∧ 0 ∉ x2.priv ∧ x2.wait ∪ x2.env.free = ∅ :=
  ⟨Proofs.lock2, Finset.mem_singleton_self _, Finset.notMem_empty _, Finset.union_empty _⟩

/-- The product outside the rest already contains the observer’s half. -/
theorem exposed_product :
    BigJoin (σ2.part (Lib.part x2.env)) (σ2.slots.filter fun i => slotOwn i) (half false) :=
  Proofs.exposed

/-- The empty take chain refutes historical (I4) on the current lazy state. -/
theorem not_noExp : ¬ NoExp sem σ2 (Lib.part x2.env) [] x2 :=
  Proofs.failed

/-- The same chain exposes a lock cell, even with the narrower revised test. -/
theorem not_cell_noExp : ¬ V7f394f5c.SC.Pool.NoExp sem σ2 (Lib.part x2.env) [] x2 :=
  Proofs.failedCell

/-- No choice of frames can restore the historical invariant here. -/
theorem not_after : ¬ oldInv σ3 q2 σ2 x2 :=
  Proofs.failsInv

/-- The historical move preservation proposition fails on this instance. -/
theorem not_move : ¬ S4MoveOk M sem E Heap.dom D Rs F Jr J J D body body id :=
  Proofs.not_move

/-- The complete historical proposition fails, with no open premises. -/
theorem not_keep : ¬ S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
  Proofs.not_keep

/-- Constant rank zero works with thread 1 as the witness. -/
theorem rank_zero : V7f394f5c.SC.Pool.CpShR x2.pool x2.priv (Lib.part x2.env) (fun _ => 0) :=
  Proofs.rank_zero

/-- Even the revised weak forward relation holds at the displayed endpoint. -/
theorem revised_weak : V7f394f5c.SC.Pool.FwdAtW M sem E Heap.dom D Rs F τ (Tree.go body)
      1 [] gh x2 (real σ3 q2) (lazyS σ2 x2) :=
  Proofs.revisedWeak

/-- Every finite justification needs a dark name. There are none here. -/
theorem no_reason {ℓ : ℕ} : ¬ CpReason x2.pool.lk x2.priv (x2.wait ∪ x2.env.free) ℓ :=
  Proofs.noReason

/-- The revised strong relation rejects this endpoint. -/
theorem not_revised_strong :
    ¬ V7f394f5c.SC.Pool.FwdAt M sem E Heap.dom D Rs F τ (Tree.go body)
      1 [] gh x2 (real σ3 q2) (lazyS σ2 x2) :=
  Proofs.rejected

/-- Revised S3 and S4 supply a different lazy endpoint for the same real release.
The first move and the finite suffix are unmarked. No particular schedule is claimed. -/
theorem different_match :
    ∃ (θ : FinPerm ℕ) (pre : List (ℕ × ℕ)) (gh' : BkGh ℕ) (x' : X)
      (s l' : Finset ℕ × C Z × L.Q),
      (sys M sem L).move (lazyS σ2 x1) false s ∧
      Relation.ReflTransGen (fun a b => (sys M sem L).move a false b) s l' ∧
      V7f394f5c.SC.Pool.FwdAt M sem E Heap.dom D Rs F τ (Tree.go body) θ pre gh' x' (real σ3 q2) l' ∧
      V7f394f5c.SC.Pool.S4Inv M sem E Heap.dom D Rs F Jr J body body id D θ pre x' (real σ3 q2) l' ∧
      l' ≠ lazyS σ2 x2 :=
  Proofs.differentMatch

end SSA.StageSelfLock
