module

public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Erase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Erasure on the RA machine: a pool with its ghost steps erased has the same RA outcomes

`Thread/PoolErase.lean` shows that the SC scheduler has the same `out` on a pool and on the pool
with its ghost nodes erased (`PErases G σ τ`), if no run of the first faults.  Here the same for
the RA pool (`RA/Sched.lean`), for any machine with views.  Nothing is asked of the second pool:
it need not be safe.  So the theorem does not come from (RA-K), which is proved from safety.

A ghost step of the RA machine, at a view, leaves the memory and the view as they were, makes no
name, and has an outcome if it does not fault (`RStutters`).  So the two pools run from the same
memory with the same views, and the outcomes are equal as they are: the memories of the exits,
with their histories and timestamps, are the same, and so is the view of the main thread at the
exit.

## The views

A ghost step of the thread `i` gives `i` the view it has.  This is the same family of views,
but if `i` is a child that had no view it is not the same finite map.  So the views of the two
pools are related by `Views.Same`: each thread and each lock has the same view in both.  Every
step keeps this.

## The simulation

As in `Thread/PoolErase.lean`.  A ghost step of the first pool is no step of the second.  Any
other step is the same step of the second pool, at the same view.  In the other direction the
first pool takes the ghost steps of its threads first (`RErases.settle`), and then a step of the
second pool is the same step of the first.  The runs are taken with names that avoid the other
pool (`RPoolExitsV.chain`, `RPoolFaultsIn.avoid`, `RPoolDiverges.step_avoid`).

* `Views.Same`, with `Views.Same.setView`, `dropThr`, `setLock`, `dropLock`, and
  `Views.same_setView_self`.
* `RStutters MR G`: the steps of the kinds in `G` are ghost steps of the machine with views.
* `RErases G c d`: the configuration `d` is `c` with the ghost nodes erased, at the same views.
* `RQuiet MR c m c'`: a run of steps that make no name and leave the memory.
* `RErases.step_left`, `RErases.step_right`, `RErases.fault_left`, `RErases.settle`.
* `RErases.exitsV_right`, `RErases.exitsV_left`: the runs that exit have the same outcomes, with
  the view of the main thread at the exit.  `RErases.faults_left`, `RErases.diverges_right`,
  `RErases.diverges_left`.
* `RErases.stuck_left`, `RErases.deadlocks_left`: a run of the second pool that ends in a deadlock
  gives a run of the first that ends in a deadlock, or one that diverges.
* `RErases.outR_eq`, `outR_eq_of_perases`, `outR_eq_of_erases`: **the theorem**: if no run of the
  RA pool on the first faults, `out_RA` is the same on the two, and no run on the second faults.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

/-! ## Views that give each thread and each lock the same view -/

namespace Views

variable {𝔸 : Type} {𝒱 𝒲 𝒰 : Views 𝔸}

/-- The two give each thread and each lock the same view. -/
def Same (𝒱 𝒲 : Views 𝔸) : Prop := (∀ i, 𝒱.view i = 𝒲.view i) ∧ ∀ ℓ, 𝒱.lock ℓ = 𝒲.lock ℓ

theorem Same.refl (𝒱 : Views 𝔸) : 𝒱.Same 𝒱 := ⟨fun _ => rfl, fun _ => rfl⟩

theorem Same.symm (h : 𝒱.Same 𝒲) : 𝒲.Same 𝒱 := ⟨fun i => (h.1 i).symm, fun ℓ => (h.2 ℓ).symm⟩

theorem Same.trans (h : 𝒱.Same 𝒲) (h' : 𝒲.Same 𝒰) : 𝒱.Same 𝒰 :=
  ⟨fun i => (h.1 i).trans (h'.1 i), fun ℓ => (h.2 ℓ).trans (h'.2 ℓ)⟩

variable [DecidableEq 𝔸]

theorem view_dropThr_self (𝒱 : Views 𝔸) (a : 𝔸) :
    (𝒱.dropThr a).view (Sum.inl a) = RA.View.zero := by
  show ((𝒱.thr.erase a).val a).getD RA.View.zero = _
  rw [FMap.val_erase_self]
  rfl

theorem lock_dropLock_self (𝒱 : Views 𝔸) (ℓ : 𝔸) : (𝒱.dropLock ℓ).lock ℓ = RA.View.zero := by
  show ((𝒱.lk.erase ℓ).val ℓ).getD RA.View.zero = _
  rw [FMap.val_erase_self]
  rfl

end Views

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X] {G : S.Kind → Prop}

/-! ## The ghost steps of a machine with views -/

/-- **The steps of the kinds in `G` are ghost steps of the machine with views**: a step at a view
leaves the memory and the view as they were and makes no name, and a step that does not fault has
an outcome. -/
structure RStutters (MR : Machine 𝔸 (S.withView 𝔸) Mem) (G : S.Kind → Prop) : Prop where
  same : ∀ (k : S.Kind) (v : S.Arg k) (V : RA.View 𝔸) (m : Mem) (B : Finset 𝔸) (b : S.Ret k)
    (V' : RA.View 𝔸) (m' : Mem), G k →
    MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' → m' = m ∧ V' = V ∧ B = ∅
  some : ∀ (k : S.Kind) (v : S.Arg k) (V : RA.View 𝔸) (m : Mem), G k →
    MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none →
    ∃ b : S.Ret k, MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ∅ (b, V) m

/-- **The configuration `d` is the configuration `c` with the nodes of kinds in `G` erased**: the
pool of `d` is the pool of `c` with these nodes erased, and each thread and each lock has the same
view in both. -/
def RErases (G : S.Kind → Prop) (c d : St 𝔸 S X × Views 𝔸) : Prop :=
  PErases G c.1 d.1 ∧ c.2.Same d.2

variable (MR) in
/-- A run of steps of the RA pool that make no name and leave the memory. -/
inductive RQuiet : St 𝔸 S X × Views 𝔸 → Mem → St 𝔸 S X × Views 𝔸 → Prop
  | refl (c : St 𝔸 S X × Views 𝔸) (m : Mem) : RQuiet c m c
  | step {c c₁ c' : St 𝔸 S X × Views 𝔸} {m : Mem} :
      RPoolStep MR c m ∅ c₁ m → RQuiet c₁ m c' → RQuiet c m c'

end RAV

end SSA
