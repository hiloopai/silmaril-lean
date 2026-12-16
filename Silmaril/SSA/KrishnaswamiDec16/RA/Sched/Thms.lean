module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Sched

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Sched.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type}

namespace Views

variable [DecidableEq 𝔸]

theorem view_setView_of_ne (𝒱 : Views 𝔸) {i j : Thr 𝔸} (h : j ≠ i) (V : RA.View 𝔸) :
    (𝒱.setView i V).view j = 𝒱.view j :=
  proof_view_setView_of_ne 𝒱 h V

theorem lock_setView (𝒱 : Views 𝔸) (i : Thr 𝔸) (V : RA.View 𝔸) (ℓ : 𝔸) :
    (𝒱.setView i V).lock ℓ = 𝒱.lock ℓ := by
  cases i <;> rfl

theorem view_setLock (𝒱 : Views 𝔸) (ℓ : 𝔸) (V : RA.View 𝔸) (i : Thr 𝔸) :
    (𝒱.setLock ℓ V).view i = 𝒱.view i := by
  cases i <;> rfl

theorem view_dropLock (𝒱 : Views 𝔸) (ℓ : 𝔸) (i : Thr 𝔸) : (𝒱.dropLock ℓ).view i = 𝒱.view i := by
  cases i <;> rfl

theorem lock_setLock_self (𝒱 : Views 𝔸) (ℓ : 𝔸) (V : RA.View 𝔸) : (𝒱.setLock ℓ V).lock ℓ = V := by
  show ((𝒱.lk.insert ℓ V).val ℓ).getD RA.View.zero = V
  rw [FMap.val_insert_self]
  rfl

theorem lock_setLock_of_ne (𝒱 : Views 𝔸) {ℓ ℓ' : 𝔸} (h : ℓ' ≠ ℓ) (V : RA.View 𝔸) :
    (𝒱.setLock ℓ V).lock ℓ' = 𝒱.lock ℓ' := by
  show ((𝒱.lk.insert ℓ V).val ℓ').getD RA.View.zero = _
  rw [FMap.val_insert_of_ne _ h]
  rfl

theorem lock_dropLock_of_ne (𝒱 : Views 𝔸) {ℓ ℓ' : 𝔸} (h : ℓ' ≠ ℓ) :
    (𝒱.dropLock ℓ).lock ℓ' = 𝒱.lock ℓ' := by
  show ((𝒱.lk.erase ℓ).val ℓ').getD RA.View.zero = _
  rw [FMap.val_erase_of_ne _ h]
  rfl

theorem lock_dropThr (𝒱 : Views 𝔸) (a ℓ : 𝔸) : (𝒱.dropThr a).lock ℓ = 𝒱.lock ℓ := rfl

theorem view_dropThr_of_ne (𝒱 : Views 𝔸) {a : 𝔸} {j : Thr 𝔸} (h : j ≠ Sum.inl a) :
    (𝒱.dropThr a).view j = 𝒱.view j :=
  proof_view_dropThr_of_ne 𝒱 h

/-! ### Names -/

variable [Infinite 𝔸]

theorem supp_eq (𝒱 : Views 𝔸) :
    supp (𝔸 := 𝔸) 𝒱 = supp 𝒱.main ∪ (supp 𝒱.thr ∪ supp 𝒱.lk) :=
  proof_supp_eq 𝒱

theorem supp_mk (V : RA.View 𝔸) (t l : FMap 𝔸 (RA.View 𝔸)) :
    supp (𝔸 := 𝔸) (mk V t l) = supp V ∪ (supp t ∪ supp l) := supp_eq _

/-- The names of the view of a thread are names of the views. -/
theorem supp_view_subset (𝒱 : Views 𝔸) (i : Thr 𝔸) : supp (𝔸 := 𝔸) (𝒱.view i) ⊆ supp 𝒱 :=
  proof_supp_view_subset 𝒱 i

/-- The names of the view of a lock are names of the views. -/
theorem supp_lock_subset (𝒱 : Views 𝔸) (ℓ : 𝔸) : supp (𝔸 := 𝔸) (𝒱.lock ℓ) ⊆ supp 𝒱 :=
  proof_supp_lock_subset 𝒱 ℓ

end Views

variable [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {X : Type} [Nominal 𝔸 X]

variable {MR}

theorem RPoolReaches.trans {c c' c'' : St 𝔸 S X × Views 𝔸} {m m' m'' : Mem}
    (h : RPoolReaches MR c m c' m') (h' : RPoolReaches MR c' m' c'' m'') :
    RPoolReaches MR c m c'' m'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

/-- A configuration from which no run faults does not fault. -/
theorem not_fault_of_not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem} (h : ¬ RPoolFaults MR c m) :
    ¬ RPoolFault MR c m := fun hf => h ⟨c, m, .refl c m, hf⟩

/-- No run faults after a step of a configuration from which no run faults. -/
theorem not_faults_step {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : ¬ RPoolFaults MR c m) (hs : RPoolStep MR c m B c' m') : ¬ RPoolFaults MR c' m' := by
  rintro ⟨c'', m'', hr, hf⟩
  exact h ⟨c'', m'', .step hs hr, hf⟩

/-- The names that a step of the RA pool makes are new for the state of the scheduler. -/
theorem RPoolStep.disjoint_st {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep MR c m B c' m') : Disjoint B (supp c.1) :=
  RPoolStep.proof_disjoint_st h

/-- They are new for the views. -/
theorem RPoolStep.disjoint_views {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep MR c m B c' m') : Disjoint B (supp c.2) :=
  RPoolStep.proof_disjoint_views h

/-- They are new for the memory. -/
theorem RPoolStep.disjoint_mem {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep MR c m B c' m') : Disjoint B (supp m) :=
  RPoolStep.proof_disjoint_mem h

/-! ## The RA pool and the SC pool, step by step -/

section Over

variable {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

/-- **A step of the RA pool is a step of the SC pool** from the erased memory, with the same
names.  No hypothesis on the configuration. -/
theorem RPoolStep.erase {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (h : RPoolStep R.MR c m B c' m') : M.PoolStep c.1 (R.erase m) B c'.1 (R.erase m') :=
  RPoolStep.proof_erase R h

/-- A run of the RA pool that exits is a run of the SC pool from the erased memory that exits. -/
theorem RPoolExits.erase {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (h : RPoolExits R.MR c m B x m') : M.PoolExits c.1 (R.erase m) B x (R.erase m') := by
  induction h with
  | done hx => exact .done hx
  | step hs _ ih => exact .step (hs.erase R) ih

/-- A run of the RA pool is a run of the SC pool from the erased memory. -/
theorem RPoolReaches.erase {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    (h : RPoolReaches R.MR c m c' m') : M.PoolReaches c.1 (R.erase m) c'.1 (R.erase m') := by
  induction h with
  | refl => exact .refl _ _
  | step hs _ ih => exact .step (hs.erase R) ih

/-- **Where the SC pool faults from the erased memory, the RA pool faults.** -/
theorem rpoolFault_of_poolFault {σ : St 𝔸 S X} {m : Mem} (h : M.PoolFault σ (R.erase m))
    (𝒱 : Views 𝔸) : RPoolFault R.MR (σ, 𝒱) m :=
  proof_rpoolFault_of_poolFault R h 𝒱

/-- A fault of the RA pool is a fault of the SC pool from the erased memory, or a race: an action
that faults at the view of its thread and does not fault in the SC machine. -/
theorem RPoolFault.cases {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m : Mem}
    (h : RPoolFault R.MR (σ, 𝒱) m) :
    M.PoolFault σ (R.erase m) ∨
      ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
        (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
        σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧
          R.MR.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m = none ∧
          M.step ⟨k, v⟩ (R.erase m) ≠ none :=
  RPoolFault.proof_cases R h

/-- The names of the argument of the node of a thread are names of the state. -/
theorem supp_arg_subset {σ : St 𝔸 S X} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (htr : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ)) : supp (𝔸 := 𝔸) v ⊆ supp σ :=
  proof_supp_arg_subset htr

/-- **Where the RA pool does not fault, a step of the SC pool from the erased memory whose names
are new to the views and to the memory is the erasure of a step of the RA pool.** -/
theorem rpoolStep_of_poolStep {σ σ' : St 𝔸 S X} {𝒱 : Views 𝔸} {m : Mem} {h' : W} {B : Finset 𝔸}
    (hs : M.PoolStep σ (R.erase m) B σ' h') (hnf : ¬ RPoolFault R.MR (σ, 𝒱) m)
    (hd𝒱 : Disjoint B (supp 𝒱)) (hdm : Disjoint B (supp m)) :
    ∃ 𝒱' m', RPoolStep R.MR (σ, 𝒱) m B (σ', 𝒱') m' ∧ R.erase m' = h' :=
  proof_rpoolStep_of_poolStep R hs hnf hd𝒱 hdm

end Over

end RAV

end SSA
