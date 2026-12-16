module

public import Silmaril.SSA.Krishnaswami9BA.RA.Erase.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Erase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Erase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

namespace Views

variable {𝔸 : Type} {𝒱 𝒲 𝒰 : Views 𝔸}

variable [DecidableEq 𝔸]

theorem Same.setView (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (V : RA.View 𝔸) :
    (𝒱.setView i V).Same (𝒲.setView i V) :=
  Same.proof_setView h i V

theorem Same.dropThr (h : 𝒱.Same 𝒲) (a : 𝔸) : (𝒱.dropThr a).Same (𝒲.dropThr a) :=
  Same.proof_dropThr h a

theorem Same.setLock (h : 𝒱.Same 𝒲) (ℓ : 𝔸) (V : RA.View 𝔸) :
    (𝒱.setLock ℓ V).Same (𝒲.setLock ℓ V) :=
  Same.proof_setLock h ℓ V

theorem Same.dropLock (h : 𝒱.Same 𝒲) (ℓ : 𝔸) : (𝒱.dropLock ℓ).Same (𝒲.dropLock ℓ) :=
  Same.proof_dropLock h ℓ

/-- To give a thread the view it has is to change no view. -/
theorem same_setView_self (𝒱 : Views 𝔸) (i : Thr 𝔸) : (𝒱.setView i (𝒱.view i)).Same 𝒱 :=
  proof_same_setView_self 𝒱 i

/-- The views after `fork`. -/
theorem Same.fork (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (a : 𝔸) :
    (𝒱.setView (Sum.inl a) (𝒱.view i)).Same (𝒲.setView (Sum.inl a) (𝒲.view i)) :=
  Same.proof_fork h i a

/-- The views after `join`. -/
theorem Same.join (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (a : 𝔸) :
    ((𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a).Same
      ((𝒲.setView i (𝒲.view i ⊔ 𝒲.view (Sum.inl a))).dropThr a) :=
  Same.proof_join h i a

/-- The views after `newlock` and `release`. -/
theorem Same.store (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (ℓ : 𝔸) :
    (𝒱.setLock ℓ (𝒱.view i)).Same (𝒲.setLock ℓ (𝒲.view i)) :=
  Same.proof_store h i ℓ

/-- The views after `acquire` and `destroy`. -/
theorem Same.take (h : 𝒱.Same 𝒲) (i : Thr 𝔸) (ℓ : 𝔸) :
    ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ).Same
      ((𝒲.setView i (𝒲.view i ⊔ 𝒲.lock ℓ)).dropLock ℓ) :=
  Same.proof_take h i ℓ

end Views

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X] {G : S.Kind → Prop}

section Quiet

variable {c c' c'' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}

theorem RQuiet.trans (h : RQuiet MR c m c') (h' : RQuiet MR c' m c'') : RQuiet MR c m c'' :=
  RQuiet.proof_trans h h'

theorem RQuiet.exitsV {x : X} {V : RA.View 𝔸} (h : RQuiet MR c m c')
    (hex : RPoolExitsV MR c' m B x V m') : RPoolExitsV MR c m B x V m' :=
  RQuiet.proof_exitsV h hex

theorem RQuiet.reaches (h : RQuiet MR c m c') : RPoolReaches MR c m c' m :=
  RQuiet.proof_reaches h

theorem RQuiet.faults (h : RQuiet MR c m c') (hf : RPoolFaults MR c' m) : RPoolFaults MR c m :=
  RQuiet.proof_faults h hf

end Quiet

namespace RErases

variable {σ τ : St 𝔸 S X} {𝒱 𝒲 : Views 𝔸} {c d c' d' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
  {B : Finset 𝔸}

/-! ### One step -/

/-- **A step of the first pool**, with names that are new for the second: a ghost step, which
keeps the relation, or the same step of the second pool. -/
theorem step_left (hG : RStutters MR G) (h : RErases G (σ, 𝒱) (τ, 𝒲))
    (hs : RPoolStep MR (σ, 𝒱) m B c' m') (hB : Disjoint B (supp τ))
    (hB' : Disjoint B (supp 𝒲)) :
    (ObStep G σ c'.1 ∧ RErases G c' (τ, 𝒲) ∧ m' = m ∧ B = ∅) ∨
      ∃ d', RPoolStep MR (τ, 𝒲) m B d' m' ∧ RErases G c' d' :=
  proof_step_left hG h hs hB hB'

/-- **A step of the second pool**, with names that are new for the first, is the same step of the
first, at the same view, if no thread of the first whose erasure is not `⊥` is at a ghost node. -/
theorem step_right (h : RErases G (σ, 𝒱) (τ, 𝒲)) (hset : Settled G σ τ)
    (hs : RPoolStep MR (τ, 𝒲) m B d' m') (hB : Disjoint B (supp σ))
    (hB' : Disjoint B (supp 𝒱)) :
    ∃ c', RPoolStep MR (σ, 𝒱) m B c' m' ∧ RErases G c' d' :=
  proof_step_right h hset hs hB hB'

/-- A fault of the second pool is a fault of the first, if no thread of the first whose erasure
is not `⊥` is at a ghost node.  A race of the second pool is a race of the first: the same action
at the same view in the same memory. -/
theorem fault_left (h : RErases G (σ, 𝒱) (τ, 𝒲)) (hset : Settled G σ τ)
    (hf : RPoolFault MR (τ, 𝒲) m) : RPoolFault MR (σ, 𝒱) m :=
  proof_fault_left h hset hf

/-! ### The ghost steps of the first pool, taken first -/

/-- A thread of the first pool takes its ghost steps: the others stay. -/
theorem settle_thread (hG : RStutters MR G) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (hfin : Tree.ObFin (obAct 𝔸 S G) t) :
    ∀ c : St 𝔸 S X × Views 𝔸, RErases G c d → ¬ RPoolFaults MR c m → c.1.tree i = some t →
      ∃ c', RQuiet MR c m c' ∧ RErases G c' d ∧ (∀ j, j ≠ i → c'.1.tree j = c.1.tree j) ∧
        ∃ t', c'.1.tree i = some t' ∧ ¬ Tree.IsOb (obAct 𝔸 S G) t' :=
  proof_settle_thread hG hfin

/-- **The first pool takes its ghost steps**: after them no thread whose erasure is not `⊥` is at
a ghost node.  The steps end because such a thread has no infinite path of ghost nodes, and none
faults because no run of the pool does.  They leave the memory, and each view. -/
theorem settle (hG : RStutters MR G) (h : RErases G c d) (hnf : ¬ RPoolFaults MR c m) :
    ∃ c', RQuiet MR c m c' ∧ RErases G c' d ∧ Settled G c'.1 d.1 :=
  proof_settle hG h hnf

/-- **A run of the first pool that exits has the outcome of a run of the second**, with the same
view of the main thread at the exit. -/
theorem exitsV_right (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d) {x : X}
    {V : RA.View 𝔸} (hex : RPoolExitsV MR c m B x V m') :
    ∃ B₁ x₁ V₁ m₁, RPoolExitsV MR d m B₁ x₁ V₁ m₁ ∧
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) :=
  proof_exitsV_right hE hG h hex

/-- **A run of the second pool that exits has the outcome of a run of the first**, with the same
view of the main thread at the exit, if no run of the first faults. -/
theorem exitsV_left (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hnf : ¬ RPoolFaults MR c m) {x : X} {V : RA.View 𝔸} (hex : RPoolExitsV MR d m B x V m') :
    ∃ B₁ x₁ V₁ m₁, RPoolExitsV MR c m B₁ x₁ V₁ m₁ ∧
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) :=
  proof_exitsV_left hE hG h hnf hex

/-! ### Faults -/

/-- **If a run of the second pool faults, a run of the first faults.**  The fault may be a
race. -/
theorem faults_left (hE : MR.Equivariant) (hG : RStutters MR G) :
    ∀ (n : ℕ) (c d : St 𝔸 S X × Views 𝔸) (m : Mem), RErases G c d → RPoolFaultsIn MR n d m →
      RPoolFaults MR c m :=
  proof_faults_left hE hG

/-! ### Divergence -/

/-- **If a run of the first pool diverges, a run of the second diverges.** -/
theorem diverges_right (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hd : RPoolDiverges MR c m) : RPoolDiverges MR d m :=
  proof_diverges_right hE hG h hd

/-- **If a run of the second pool diverges, a run of the first diverges**, if no run of the first
faults.  Where a thread of the first is at a ghost node it takes that step, and the second pool
waits. -/
theorem diverges_left (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hnf : ¬ RPoolFaults MR c m) (hd : RPoolDiverges MR d m) : RPoolDiverges MR c m :=
  proof_diverges_left hE hG h hnf hd

/-! ### Deadlock -/

/-- A configuration of the second pool that is stuck, with no thread at `⊥`, is one of the first,
if no thread of the first whose erasure is not `⊥` is at a ghost node. -/
theorem stuck_left (h : RErases G (σ, 𝒱) (τ, 𝒲)) (hset : Settled G σ τ)
    (hb : ∀ i, τ.tree i ≠ some ⊥) (hs : RPoolStuck9BA MR (τ, 𝒲) m) : RPoolStuck9BA MR (σ, 𝒱) m :=
  proof_stuck_left h hset hb hs

/-- **If a run of the second pool ends in a deadlock, a run of the first ends in a deadlock or
diverges**, if no run of the first faults.  The first diverges where a thread of the second is at
`⊥`: its tree in the first may be an infinite path of ghost nodes. -/
theorem deadlocks_left (hE : MR.Equivariant) (hG : RStutters MR G) :
    ∀ (n : ℕ) (c d : St 𝔸 S X × Views 𝔸) (m : Mem), RErases G c d → ¬ RPoolFaults MR c m →
      RPoolDeadlocksIn MR n d m → RPoolDeadlocks9BA MR c m ∨ RPoolDiverges MR c m :=
  proof_deadlocks_left hE hG

/-! ### `out_RA` -/

open Classical in
/-- **The RA pool has the same `out` on a configuration and on the configuration with its ghost
steps erased**, if no run from the first faults; and then no run from the second faults. -/
theorem outR_eq (hE : MR.Equivariant) (hG : RStutters MR G) (h : RErases G c d)
    (hnf : ¬ RPoolFaults MR c m) : outR MR c m = outR MR d m ∧ ¬ RPoolFaults MR d m :=
  proof_outR_eq hE hG h hnf

end RErases

/-- **Erasure on the RA machine, for pools.**  The RA pool has the same `out` on a pool and on
the pool with its ghost steps erased, from the same views and the same memory, if no run on the
first faults; and then no run on the second faults: it has no fault of the SC pool and no race. -/
theorem outR_eq_of_perases (hE : MR.Equivariant) (hG : RStutters MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) (𝒱 : Views 𝔸) {m : Mem} (hnf : ¬ RPoolFaults MR (σ, 𝒱) m) :
    outR MR (σ, 𝒱) m = outR MR (τ, 𝒱) m ∧ ¬ RPoolFaults MR (τ, 𝒱) m :=
  RErases.outR_eq hE hG ⟨h, Views.Same.refl 𝒱⟩ hnf

/-- **Erasure on the RA machine, for trees.**  The RA pool has the same `out` on a tree and on
its erasure, if no run on the tree faults; and then no run on the erasure faults. -/
theorem outR_eq_of_erases (hE : MR.Equivariant) (hG : RStutters MR G)
    {c c' : Tree (thrSig 𝔸 S).R X} (hc : HasSupp c) (hc' : HasSupp c')
    (h : Tree.Erases (obAct 𝔸 S G) c c') (𝒱 : Views 𝔸) {m : Mem}
    (hnf : ¬ RPoolFaults MR (St.init c, 𝒱) m) :
    outR MR (St.init c, 𝒱) m = outR MR (St.init c', 𝒱) m ∧
      ¬ RPoolFaults MR (St.init c', 𝒱) m :=
  outR_eq_of_perases hE hG (PErases.init hc hc' h) 𝒱 hnf

end RAV

end SSA
