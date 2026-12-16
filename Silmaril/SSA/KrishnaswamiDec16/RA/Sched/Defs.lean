module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The RA scheduler (notes/concurrent/ra/model.md R4)

A state of the RA scheduler is a state of the SC scheduler with views beside it: a view for the
main thread, a view for each child, and a view for each free lock.  The steps are those of the SC
pool (`Thread/Pool.lean`), and an action of the model is run at the view of its thread.

* `Views`: the views of a state, with `view i` of a thread, `lock ℓ` of a lock, and the updates.
* `RPoolStep MR`: one step of the RA pool; `RPoolFault MR`: a thread is at an action that faults at
  its view, or at a thread node whose check fails.
* `RPoolExits`, `RPoolReaches`, `RPoolFaults`, `RPoolDiverges`, and `outR`: the runs, and `out`.
* For `R : Over M Mem`, with no hypothesis on the configuration ((RA-A′)):
  - `RPoolStep.erase`: a step of the RA pool is a step of the SC pool from the erased memory, with
    the same names;
  - `rpoolFault_of_poolFault`: where the SC pool faults from the erased memory, the RA pool faults;
  - `rpoolStep_of_poolStep`: where the RA pool does not fault, a step of the SC pool from the erased memory
    whose names are new to the views and the memory is the erasure of a step of the RA pool;
  - `RPoolFault.cases`: a fault of the RA pool is a fault of the SC pool, or a race.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

/-! ## The views of a state -/

/-- The views of a state of the scheduler: the view of the main thread, the views of the children,
and the views of the free locks. -/
def Views (𝔸 : Type) : Type := RA.View 𝔸 × FMap 𝔸 (RA.View 𝔸) × FMap 𝔸 (RA.View 𝔸)

instance Views.instNominal [DecidableEq 𝔸] [Infinite 𝔸] : Nominal 𝔸 (Views 𝔸) :=
  inferInstanceAs (Nominal 𝔸 (RA.View 𝔸 × FMap 𝔸 (RA.View 𝔸) × FMap 𝔸 (RA.View 𝔸)))

namespace Views

/-- The views with these three parts. -/
def mk (V : RA.View 𝔸) (t l : FMap 𝔸 (RA.View 𝔸)) : Views 𝔸 := (V, t, l)

/-- The view of the main thread. -/
def main (𝒱 : Views 𝔸) : RA.View 𝔸 := 𝒱.1

/-- The views of the children. -/
def thr (𝒱 : Views 𝔸) : FMap 𝔸 (RA.View 𝔸) := 𝒱.2.1

/-- The views of the free locks. -/
def lk (𝒱 : Views 𝔸) : FMap 𝔸 (RA.View 𝔸) := 𝒱.2.2

@[simp] theorem main_mk (V : RA.View 𝔸) (t l : FMap 𝔸 (RA.View 𝔸)) : (mk V t l).main = V := rfl

@[simp] theorem thr_mk (V : RA.View 𝔸) (t l : FMap 𝔸 (RA.View 𝔸)) : (mk V t l).thr = t := rfl

@[simp] theorem lk_mk (V : RA.View 𝔸) (t l : FMap 𝔸 (RA.View 𝔸)) : (mk V t l).lk = l := rfl

/-- The view of a thread.  A child with no view has seen nothing. -/
def view (𝒱 : Views 𝔸) : Thr 𝔸 → RA.View 𝔸
  | .inl a => (𝒱.thr.val a).getD RA.View.zero
  | .inr _ => 𝒱.main

/-- The view of a lock.  A lock with no view has the view that has seen nothing. -/
def lock (𝒱 : Views 𝔸) (ℓ : 𝔸) : RA.View 𝔸 := (𝒱.lk.val ℓ).getD RA.View.zero

theorem view_inl (𝒱 : Views 𝔸) (a : 𝔸) :
    𝒱.view (Sum.inl a) = (𝒱.thr.val a).getD RA.View.zero := rfl

theorem view_inr (𝒱 : Views 𝔸) (u : PUnit) : 𝒱.view (Sum.inr u) = 𝒱.main := rfl

/-- The views of the state with the main thread only, at the view `V`. -/
def init (V : RA.View 𝔸) : Views 𝔸 := mk V FMap.empty FMap.empty

variable [DecidableEq 𝔸]

/-- Give the thread `i` the view `V`. -/
def setView (𝒱 : Views 𝔸) : Thr 𝔸 → RA.View 𝔸 → Views 𝔸
  | .inl a, V => mk 𝒱.main (𝒱.thr.insert a V) 𝒱.lk
  | .inr _, V => mk V 𝒱.thr 𝒱.lk

/-- The view of the child `a` is gone. -/
def dropThr (𝒱 : Views 𝔸) (a : 𝔸) : Views 𝔸 := mk 𝒱.main (𝒱.thr.erase a) 𝒱.lk

/-- The lock `ℓ` is free, with the view `V`. -/
def setLock (𝒱 : Views 𝔸) (ℓ : 𝔸) (V : RA.View 𝔸) : Views 𝔸 :=
  mk 𝒱.main 𝒱.thr (𝒱.lk.insert ℓ V)

/-- The view of the lock `ℓ` is gone. -/
def dropLock (𝒱 : Views 𝔸) (ℓ : 𝔸) : Views 𝔸 := mk 𝒱.main 𝒱.thr (𝒱.lk.erase ℓ)

theorem view_setView_self (𝒱 : Views 𝔸) (i : Thr 𝔸) (V : RA.View 𝔸) :
    (𝒱.setView i V).view i = V := by
  cases i with
  | inl a => show ((𝒱.thr.insert a V).val a).getD RA.View.zero = V; rw [FMap.val_insert_self]; rfl
  | inr u => rfl

end Views

/-! ## The steps -/

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

/-- One step of the RA pool: a thread of `σ` takes one step, at its view, and makes the names `B`
private.  The names `B` are new for `σ`, for the views and for `m`.  An action of the model is run
at the view of the thread, which becomes the view that the action returns.  `fork` and `newlock`
copy the view of the thread, `release` stores it in the lock, and `join`, `acquire` and `destroy`
join the view of the child or of the lock into it. -/
inductive RPoolStep : St 𝔸 S X × Views 𝔸 → Mem → Finset 𝔸 → St 𝔸 S X × Views 𝔸 → Mem → Prop
  /-- an action of the model takes a step of the machine at the view of the thread -/
  | base {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X} {m m' : Mem} {B : Finset 𝔸}
      {b : S.Ret k} {V' : RA.View 𝔸} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) →
      MR.ActStep (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
      Disjoint B (supp σ) → Disjoint B (supp 𝒱) →
      RPoolStep (σ, 𝒱) m B (σ.setTree i (κ b), 𝒱.setView i V') m'
  /-- `fork` adds a child with a new id, at the view of the thread -/
  | fork {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} {a : 𝔸} :
      σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) → a ∉ supp σ → a ∉ supp 𝒱 →
      a ∉ supp m →
      RPoolStep (σ, 𝒱) m {a}
        ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)),
          𝒱.setView (Sum.inl a) (𝒱.view i)) m
  /-- `join a` removes a child that is joinable and has ended, and joins its view -/
  | join {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) → σ.JoinReady a →
      RPoolStep (σ, 𝒱) m ∅
        ((σ.setTree i (κ PUnit.unit)).dropThr a,
          (𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a) m
  /-- `detach a` detaches a child that is joinable; the views do not change -/
  | detach {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) → σ.Joinable a →
      RPoolStep (σ, 𝒱) m ∅ ((σ.setTree i (κ PUnit.unit)).detach a, 𝒱) m
  /-- `newlock` adds a free lock with a new name, with the view of the thread -/
  | newlock {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} {ℓ : 𝔸} :
      σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) → ℓ ∉ supp σ → ℓ ∉ supp 𝒱 →
      ℓ ∉ supp m →
      RPoolStep (σ, 𝒱) m {ℓ}
        ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free, 𝒱.setLock ℓ (𝒱.view i)) m
  /-- `acquire ℓ` takes a free lock, and joins its view -/
  | acquire {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.free →
      RPoolStep (σ, 𝒱) m ∅
        ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.held,
          (𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) m
  /-- `release ℓ` frees a held lock, with the view of the thread -/
  | release {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.held →
      RPoolStep (σ, 𝒱) m ∅
        ((σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.free, 𝒱.setLock ℓ (𝒱.view i)) m
  /-- `destroy ℓ` removes a free lock, and joins its view -/
  | destroy {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) → σ.lk.val ℓ = some LockSt.free →
      RPoolStep (σ, 𝒱) m ∅
        ((σ.setTree i (κ PUnit.unit)).dropLock ℓ,
          (𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) m

/-- The configuration faults: an enabled thread is at an action of the model that faults in `m` at
the view of the thread, or at a thread node whose check fails. -/
inductive RPoolFault : St 𝔸 S X × Views 𝔸 → Mem → Prop
  /-- an action of the model faults at the view of the thread -/
  | base {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
      {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) →
      MR.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m = none → RPoolFault (σ, 𝒱) m
  /-- `join a`, and `a` is not a joinable child -/
  | join {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ) → ¬ σ.Joinable a → RPoolFault (σ, 𝒱) m
  /-- `detach a`, and `a` is not a joinable child -/
  | detach {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {a : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ) → ¬ σ.Joinable a → RPoolFault (σ, 𝒱) m
  /-- `acquire ℓ`, and `ℓ` is not a lock -/
  | acquire {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) → σ.lk.val ℓ = none → RPoolFault (σ, 𝒱) m
  /-- `release ℓ`, and `ℓ` is not a held lock -/
  | release {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ) → σ.lk.val ℓ ≠ some LockSt.held →
      RPoolFault (σ, 𝒱) m
  /-- `destroy ℓ`, and `ℓ` is not a free lock -/
  | destroy {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {i : Thr 𝔸} {ℓ : 𝔸}
      {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X} {m : Mem} :
      σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ) → σ.lk.val ℓ ≠ some LockSt.free →
      RPoolFault (σ, 𝒱) m

/-! ## The runs -/

/-- A run of the RA pool from `(c, m)` exits at `x` in `m'`, having made the names `B` private:
steps to a configuration that is done. -/
inductive RPoolExits : St 𝔸 S X × Views 𝔸 → Mem → Finset 𝔸 → X → Mem → Prop
  | done {c : St 𝔸 S X × Views 𝔸} {m : Mem} {x : X} : c.1.Done x → RPoolExits c m ∅ x m
  | step {c c' : St 𝔸 S X × Views 𝔸} {m m' m'' : Mem} {B B' : Finset 𝔸} {x : X} :
      RPoolStep MR c m B c' m' → RPoolExits c' m' B' x m'' → RPoolExits c m (B ∪ B') x m''

/-- Some run of the RA pool from `(c, m)` reaches `(c', m')`. -/
inductive RPoolReaches : St 𝔸 S X × Views 𝔸 → Mem → St 𝔸 S X × Views 𝔸 → Mem → Prop
  | refl (c : St 𝔸 S X × Views 𝔸) (m : Mem) : RPoolReaches c m c m
  | step {c c' c'' : St 𝔸 S X × Views 𝔸} {m m' m'' : Mem} {B : Finset 𝔸} :
      RPoolStep MR c m B c' m' → RPoolReaches c' m' c'' m'' → RPoolReaches c m c'' m''

/-- Some run of the RA pool from `(c, m)` faults. -/
def RPoolFaults (c : St 𝔸 S X × Views 𝔸) (m : Mem) : Prop :=
  ∃ c' m', RPoolReaches MR c m c' m' ∧ RPoolFault MR c' m'

/-- Some run of the RA pool from `(c, m)` diverges.  The greatest set of configurations each of
which has a thread at `⊥`, or a step into the set. -/
def RPoolDiverges (c : St 𝔸 S X × Views 𝔸) (m : Mem) : Prop :=
  ∃ 𝓓 : St 𝔸 S X × Views 𝔸 → Mem → Prop, 𝓓 c m ∧
    ∀ c m, 𝓓 c m → (∃ i, c.1.tree i = some ⊥) ∨ ∃ B c' m', RPoolStep MR c m B c' m' ∧ 𝓓 c' m'

open Classical in
/-- `out_RA(c, m)`: `none` is a fault.  Otherwise the set has the outcome of every run of the RA
pool that exits, and `none`, for `⊥`, if some run diverges. -/
noncomputable def outR (c : St 𝔸 S X × Views 𝔸) (m : Mem) :
    Option (Set (Option (Res 𝔸 (X × Mem)))) :=
  if RPoolFaults MR c m then none
  else some {o | (∃ B x m', RPoolExits MR c m B x m' ∧ o = some (Res.mk B (x, m'))) ∨
    (RPoolDiverges MR c m ∧ o = none)}

end RAV

end SSA
