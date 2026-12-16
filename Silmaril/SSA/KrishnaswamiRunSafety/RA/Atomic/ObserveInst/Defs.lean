module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostStage.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/ObserveInst.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The family -/

/-- The family of heaps `y ↦ { [d ↦ y] }`. -/
def ptsFam (d : 𝔸) : SSA.Fam 𝔸 (Val 𝔸) (Heap 𝔸) where
  sat y := {Heap.single d y}
  fs := ⟨{d}, fun π hπ y => by
    show π • ({Heap.single d y} : Set (Heap 𝔸)) = {Heap.single d (π • y)}
    rw [Set.smul_set_singleton, Heap.smul_single, hπ d (by simp)]⟩

/-! ## The program -/

section Prog

variable (Fml)

/-- `let k = newlock_at(); ret d`. -/
noncomputable def obsK (d : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R 𝔸 :=
  Tree.bind (newlockAt Fml) fun _ => Tree.ret d

/-- `let c = alloc(0); let k = newlock_at(); ret d`. -/
noncomputable def obsC (d : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R 𝔸 :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun _ => obsK Fml d

/-- The program before the `observe`: `let d = alloc(7); let c = alloc(0); let k = newlock_at();
ret d`.  A tree of the stage, with no ghost node. -/
noncomputable def obsPre : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R 𝔸 :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 7)) fun d => obsC Fml d

variable (Fam)

/-- `let x = observe(y. d ↦ y); ret x`. -/
noncomputable def obsNode (d : 𝔸) : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R (Val 𝔸) :=
  Tree.node (R := (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R)
    ⟨.inl (.inr (.observe (.base .val))), liftW Fam (ptsFam d)⟩ Tree.ret

/-- **The program**: it makes a cell, and then reads the heap by `observe`. -/
noncomputable def obsAt : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R (Val 𝔸) :=
  Tree.bind (inW Fam (obsPre Fml)) fun d => obsNode Fam Fml d

/-- `lock_at(k); ret (k, c)`. -/
noncomputable def lkK (c k : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (𝔸 × 𝔸) :=
  Tree.bind (lockAt Fml k) fun _ => Tree.ret (k, c)

/-- `let k = newlock_at(); lock_at(k); ret (k, c)`. -/
noncomputable def lkC (c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (𝔸 × 𝔸) :=
  Tree.bind (newlockAt Fml) fun k => lkK Fml c k

/-- The second program up to `lock_at`: `let c = alloc(0); let k = newlock_at(); lock_at(k);
ret (k, c)`.  A tree of the stage, with no ghost node. -/
noncomputable def lkPre : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (𝔸 × 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun c => lkC Fml c

/-- `let x = observe(y. c ↦ y); unlock_at(k); ret x`. -/
noncomputable def lkTail (k c : 𝔸) : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R (Val 𝔸) :=
  Tree.bind (obsNode Fam Fml c) fun x =>
    Tree.bind (inW Fam (unlockAt Fml k)) fun _ => Tree.ret x

/-- **The second program**: it takes the lock, and then observes what the lock protects. -/
noncomputable def obsLock : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R (Val 𝔸) :=
  Tree.bind (inW Fam (lkPre Fml)) fun kc => lkTail Fam Fml kc.1 kc.2

end Prog

/-! ## The triple, and safety -/

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : FlipSem semR app)
  {s : Finset 𝔸}

/-- What the thread has before the `observe`: `∃k c. at_1(k, Q_c) ∗ d ↦ 7`. -/
def obsPost (d : 𝔸) : VAssn 𝔸 Fam Fml :=
  fun V => {p | ∃ k c : 𝔸, p ∈ vstar (atTok Fml 1 k (S.fam c)) (ptsTo Fam Fml d (Val.num 7)) V}

/-- What the thread has after `lock_at`: `at_1(k, Q_c) ∗ ∃b ∈ {0, 1}. c ↦ b`. -/
def lkPost (r : 𝔸 × 𝔸) : VAssn 𝔸 Fam Fml :=
  vstar (atTok Fml 1 r.1 (S.fam r.2)) (bitAt Fam Fml r.2)

end FlipSem

end Atomic

end RAV

end SSA
