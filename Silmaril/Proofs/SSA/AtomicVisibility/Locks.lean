module

public import Silmaril.Proofs.SSA.AtomicVisibility.Base
public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Locks

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/WorldStep.lean`
(59941fd8). Adapt his construction of the successor: the existential
conclusions of the imported step lemmas hide the chosen parts. Use the
same joins to establish transport **before** hiding the witnesses.
-/

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped Pointwise ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {MC : Machine A (S.withView A) (CMem A Fam)}
  {MB : Beside M MC} {E : XFam A S (CMem A Fam) Fml} {Wx : WExt MB E}

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D : Finset A} {g z : APart A Fam Fml} {σ : St A S X}
  {vs : Views A} {m m' : Mem A} {d : WData A S (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml}

variable {i : Thr A} {ℓ : A} {c : Tree (thrSigF A Fml S).R X}
  {p q : APart A Fam Fml}

/-- Creation and release publish at the splitting thread's view. -/
private theorem put_lock (empty : ℓ ∈ σ.lk.dom → d.lp ℓ = emp)
    (split : ∀ l, (d.pt i).1.2.val l ≠ none → q.1.2.val l ≠ none ∨ p.1.2.val l ≠ none) :
    ∀ l U, PoolBears σ vs d l U →
      PoolBears ((σ.setTree i (Tree.forget c)).setLock ℓ .free)
        (vs.setLock ℓ (vs.view i)) ((d.setThr i c p).setLp ℓ q) l U := by
  intro l U b
  simp only [PoolBears, WData.setThr, WData.setLp, St.threads_setLock, St.threads_setTree,
    St.lk_setLock, St.lk_setTree, FMap.dom_insert, Views.view_setLock]
  rcases b with ⟨j, hj, s, le⟩ | ⟨k, hk, s, le⟩
  · by_cases e : j = i
    · subst j
      rcases split l s with share | share
      · refine .inr ⟨ℓ, Finset.mem_insert_self .., ?_⟩
        rw [Function.update_self, Views.lock_setLock_self]
        exact ⟨share, le⟩
      · refine .inl ⟨i, hj, ?_⟩
        rw [Function.update_self]
        exact ⟨share, le⟩
    · refine .inl ⟨j, hj, ?_⟩
      rw [Function.update_of_ne e]
      exact ⟨s, le⟩
  · have ne : k ≠ ℓ := by
      rintro rfl
      rw [empty hk] at s
      exact s rfl
    refine .inr ⟨k, Finset.mem_insert_of_mem hk, ?_⟩
    rw [Function.update_of_ne ne, Views.lock_setLock_of_ne _ ne]
    exact ⟨s, le⟩

/-- Acquire and destroy collect the deposit and join the two views. -/
private theorem take_lock {σ' : St A S X} {d' : WData A S (CMem A Fam) Fml X}
    (hi : i ∈ σ.threads) (ht : σ'.threads = σ.threads)
    (pt : d'.pt = Function.update d.pt i p)
    (lk : ∀ k ∈ σ.lk.dom, k ≠ ℓ → k ∈ σ'.lk.dom ∧ d'.lp k = d.lp k)
    (take : ∀ l, (d.pt i).1.2.val l ≠ none ∨ (d.lp ℓ).1.2.val l ≠ none → p.1.2.val l ≠ none) :
    ∀ l U, PoolBears σ vs d l U →
      PoolBears σ' ((vs.setView i (vs.view i ⊔ vs.lock ℓ)).dropLock ℓ) d' l U := by
  intro l U b
  simp only [PoolBears, ht, pt, Views.view_dropLock]
  rcases b with ⟨j, hj, s, le⟩ | ⟨k, hk, s, le⟩
  · refine .inl ⟨j, hj, ?_⟩
    by_cases e : j = i
    · subst j
      rw [Function.update_self, Views.view_setView_self]
      exact ⟨take l (.inl s), le.trans (RA.View.le_sup_left _ _)⟩
    · rw [Function.update_of_ne e, Views.view_setView_of_ne _ e]
      exact ⟨s, le⟩
  · by_cases e : k = ℓ
    · subst k
      refine .inl ⟨i, hi, ?_⟩
      rw [Function.update_self, Views.view_setView_self]
      exact ⟨take l (.inr s), le.trans (RA.View.le_sup_right _ _)⟩
    · obtain ⟨hk', eq⟩ := lk k hk e
      refine .inr ⟨k, hk', ?_⟩
      rw [eq, Views.lock_dropLock_of_ne _ e, Views.lock_setView]
      exact ⟨s, le⟩

theorem step_newlock (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A}
    {κ' : (thrSig A S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig A S).R X} {ℓ : A}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ')) (hℓ : ℓ ∉ D) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' ℓ)).setLock ℓ LockSt.free) (vs.setLock ℓ (vs.view i)) m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, -, rfl⟩ := h.node ht
  obtain ⟨Rf, rfl⟩ : ∃ Rf : Fml, Rf = v₁ := ⟨v₁, rfl⟩
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨-, pR, p₀, hpR, hjp, hgo⟩ := (hs.unfold.old xOld_of_thr).newlock Rf κ rfl
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have hℓz : ℓ ∉ z.2.2.1.dom := fun h' =>
    hℓ (h.zD (supp_cells_subset z (FMap.dom_subset_supp _ h')))
  have hzc := join_cell_of_not_mem (W := (CMem A Fam)) (LCell.full false Rf) hℓz
  obtain ⟨E', hE1, hE2⟩ := join_assoc (join_comm hjp) hj
  obtain ⟨pp', hp1, hp2⟩ := join_xchg hE2 hzc
  have hsafe := hgo ℓ hℓ pp' hp1
  have hℓσ : ℓ ∉ σ.lk.dom := fun h' => hℓ (h.lkD h')
  have hsR : supp (𝔸 := A) Rf ⊆ D := supp_act_of_supports hs.supports
  have hDD : D ⊆ insert ℓ D := Finset.subset_insert ℓ D
  refine ⟨insert ℓ D, ((d.setThr i (κ ℓ) pp').setLp ℓ pR).setLf ℓ Rf,
    (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full false Rf), z.2.2.2), r, hDD, ?_, valid,
    fun _ _ _ => rfl, ?_, .keep ?_⟩
  swap
  · refine .keep (Accounting.Proofs.put (d := d) (p := pp') (q := pR) (c := κ ℓ) hi ?_)
    intro a ha u
    have ne : a ≠ ℓ := fun e => hℓ (e ▸ ha)
    rw [Accounting.Proofs.mass_add a u hp1, Accounting.Proofs.mass_add a u hjp,
      Accounting.Proofs.cell_fresh a u ne]
    simp [Accounting.right, ne, add_comm]
  swap
  · apply put_lock (fun mem => (hℓσ mem).elim)
    intro l share
    exact ((share_join hjp l).1 share).imp_right (fun s => (share_join hp1 l).2 (.inl s))
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ ℓ))).setLock ℓ LockSt.free) =
            insert (WSlot.lock ℓ) (wslots σ) := by
          unfold wslots
          rw [St.threads_setLock, St.lk_setLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_insert, Finset.image_insert]
          ext s
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
        rw [e1]
        show BigJoin (((d.setThr i (κ ℓ) pp').setLp ℓ pR).part g) _ _
        rw [WData.part_setLp, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.lock ℓ by simp)]
        exact BigJoin.add2 (thr_mem_wslots.2 hi) (fun h' => hℓσ (lock_mem_wslots.1 h')) hG hE1 hp2
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_setLock] at hj
        exact h.tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_setLock, St.threads_setTree] at hj
        exact h.safe_thr hQm hSpm hDD hsafe (Views.view_setLock _ _ _ _) j
          (fun _ => Views.view_setLock _ _ _ _) hj
      hdls := fun b => by
        rw [St.mode_setLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_setLock, St.lk_setTree]
        show (z.2.2.1.insert ℓ (LCell.full false Rf)).val ℓ' =
          ((σ.lk.insert ℓ LockSt.free).val ℓ').map fun s =>
            LCell.full s.heldB (Function.update d.lf ℓ Rf ℓ')
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self, FMap.val_insert_self, Function.update_self]
          rfl
        · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e, Function.update_of_ne e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' ∈ semR (Function.update d.lf ℓ Rf ℓ') _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [Function.update_self, Function.update_self, Views.lock_setLock_self]
          exact hpR
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e, Function.update_of_ne e, Views.lock_setLock_of_ne _ e]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' = emp
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self] at hl
          cases hl
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e]
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_setLock, St.thr_dom_setTree]
        exact h.thrD.trans hDD
      zD := by
        rw [part_W1 hW1 _ _ _ hzc, supp_cell]
        exact Finset.union_subset (h.zD.trans hDD) (Finset.insert_subset_insert ℓ hsR)
      vD := (Views.supp_setLock_subset vs ℓ _).trans (Finset.insert_subset_insert ℓ
        (Finset.union_subset h.vD ((Views.supp_view_subset vs i).trans h.vD))) }

theorem step_acquire (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A} {ℓ : A}
    {κ' : (thrSig A S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig A S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ'))
    (hfree : σ.lk.val ℓ = some LockSt.free) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' PUnit.unit)).setLock ℓ LockSt.held)
      ((vs.setView i (vs.view i ⊔ vs.lock ℓ)).dropLock ℓ) m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.node ht
  have hv' : ℓ = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨cl, p₀, hcl, hjp, hgo⟩ := (hs.unfold.old xOld_of_thr).acquire ℓ κ rfl
  have hℓd : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hfree
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd)
    (by simp) h.prod
  have hz : z.2.2.1.val ℓ = some (LCell.full false (d.lf ℓ)) := h.cell_of hfree
  obtain ⟨hfml, -⟩ := cell_sub_full (Sub.trans ⟨p₀, hjp⟩ ⟨E, join_comm hjE⟩) hz
  have hpR : d.lp ℓ ∈ semR cl.fml (vs.lock ℓ) := by
    rw [hfml]
    exact h.free ℓ hfree
  obtain ⟨ab, hab1, hab2⟩ := join_xchg hjp hjE
  have hfl := cell_flip hab2 hz (Or.inr rfl) true
  obtain ⟨p₁, hp1, hp1'⟩ := join_xchg hab1 hfl
  obtain ⟨p', hp2, hp2'⟩ := join_assoc' hp1' hje
  have hsafe := hgo _ _ hpR p₁ p' hp1 hp2
  have hD : D ⊆ D ∪ supp (d.lp ℓ) ∪ supp (vs.lock ℓ) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, (d.setThr i (κ PUnit.unit) p').setLp ℓ emp,
    (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full true (d.lf ℓ)), z.2.2.2), r, hD, ?_, valid,
    fun _ _ _ => rfl, ?_, .keep ?_⟩
  swap
  · refine Accounting.Proofs.acquire hi hfree fun a _ u => ?_
    have eq : cl.setHeld false = cl := LCell.ext rfl hcl.symm rfl
    rw [Accounting.Proofs.mass_add a u hp2, Accounting.Proofs.mass_add a u hp1,
      Accounting.Proofs.mass_add a u hjp, Accounting.Proofs.flag, eq]
    simp only [WData.part]
    linarith
  swap
  · refine take_lock (p := p') hi (by rw [St.threads_setLock, St.threads_setTree]) rfl ?_ ?_
    · intro k hk ne
      rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert]
      exact ⟨Finset.mem_insert_of_mem hk, Function.update_of_ne ne _ _⟩
    · intro l share
      apply (share_join hp2 l).2
      refine share.imp_left fun s => (share_join hp1 l).2 (.inl ?_)
      exact ((share_join hjp l).1 s).resolve_right (fun ne => ne rfl)
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).setLock ℓ LockSt.held) =
            wslots σ := by
          unfold wslots
          rw [St.threads_setLock, St.lk_setLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_insert, Finset.insert_eq_of_mem hℓd]
        rw [e1, WData.part_setLp, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.lock ℓ by simp)]
        exact BigJoin.keep2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd) (by simp) he
          (join_comm (join_emp e)) hp2'
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_setLock] at hj
        exact h.tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_setLock, St.threads_setTree] at hj
        rw [Views.view_dropLock]
        exact h.safe_thr hQm hSpm hD hsafe (Views.view_setView_self _ _ _) j
          (fun e => Views.view_setView_of_ne _ e _) hj
      hdls := fun b => by
        rw [St.mode_setLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_setLock, St.lk_setTree]
        show (z.2.2.1.insert ℓ (LCell.full true (d.lf ℓ))).val ℓ' =
          ((σ.lk.insert ℓ LockSt.held).val ℓ').map fun s => LCell.full s.heldB (d.lf ℓ')
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ emp ℓ' ∈ semR (d.lf ℓ') _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self] at hl
          cases hl
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e, Views.lock_dropLock_of_ne _ e, Views.lock_setView]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ emp ℓ' = emp
        by_cases e : ℓ' = ℓ
        · subst e
          rw [Function.update_self]
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e]
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_setLock, St.thr_dom_setTree]
        exact h.thrD.trans hD
      zD := by
        rw [supp_cell_flip hW1 hab2 hfl rfl]
        exact h.zD.trans hD
      vD := ((Views.supp_dropLock_subset _ _).trans (Views.supp_setView_subset vs i _)).trans
        (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hsafe.supp_view)
          ((h.supp_thr hi).trans hD)) }

theorem step_release (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A} {ℓ : A}
    {κ' : (thrSig A S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig A S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ'))
    (hheld : σ.lk.val ℓ = some LockSt.held) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' PUnit.unit)).setLock ℓ LockSt.free) (vs.setLock ℓ (vs.view i)) m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.node ht
  have hv' : ℓ = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨cl, p₀, pR, p₁, hcl, -, hjp, hpR, hjR, hgo⟩ :=
    (hs.unfold.old xOld_of_thr).release ℓ κ rfl
  have hℓd : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hheld
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd)
    (by simp) h.prod
  have hje' : Join (d.lp ℓ) e E := hje
  rw [h.held ℓ hheld] at hje'
  obtain rfl : e = E := join_func (join_comm (join_emp e)) hje'
  have hz : z.2.2.1.val ℓ = some (LCell.full true (d.lf ℓ)) := h.cell_of hheld
  obtain ⟨hfml, -⟩ := cell_sub_full (Sub.trans ⟨p₀, hjp⟩ ⟨e, join_comm hjE⟩) hz
  rw [hfml] at hpR
  obtain ⟨ab, hab1, hab2⟩ := join_xchg hjp hjE
  have hfl := cell_flip hab2 hz (Or.inl hcl) false
  obtain ⟨q, hq1, hq2⟩ := join_xchg hab1 hfl
  obtain ⟨p', hp1, hp2⟩ := join_assoc hjR hq1
  obtain ⟨E', hE1, hE2⟩ := join_assoc (join_comm hp2) hq2
  have hsafe := hgo p' hp1
  refine ⟨D, (d.setThr i (κ PUnit.unit) p').setLp ℓ pR,
    (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full false (d.lf ℓ)), z.2.2.2), r, subset_rfl, ?_, valid,
    fun _ _ _ => rfl, ?_, .keep ?_⟩
  swap
  · refine .keep (Accounting.Proofs.put hi fun a _ u => ?_)
    have eq : cl.setHeld true = cl := LCell.ext rfl hcl.symm rfl
    have f := Accounting.Proofs.flag a u (k := ℓ) cl
    rw [eq] at f
    rw [Accounting.Proofs.mass_add a u hp1, Accounting.Proofs.mass_add a u hjp,
      Accounting.Proofs.mass_add a u hjR]
    linarith
  swap
  · apply put_lock (fun _ => h.held ℓ hheld)
    intro l share
    have s := ((share_join hjp l).1 share).resolve_right (fun ne => ne rfl)
    exact ((share_join hjR l).1 s).imp_right (fun b => (share_join hp1 l).2 (.inl b))
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).setLock ℓ LockSt.free) =
            wslots σ := by
          unfold wslots
          rw [St.threads_setLock, St.lk_setLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_insert, Finset.insert_eq_of_mem hℓd]
        rw [e1, WData.part_setLp, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.lock ℓ by simp)]
        exact BigJoin.keep2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd) (by simp) he hE1 hE2
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_setLock] at hj
        exact h.tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_setLock, St.threads_setTree] at hj
        exact h.safe_thr hQm hSpm subset_rfl hsafe (Views.view_setLock _ _ _ _) j
          (fun _ => Views.view_setLock _ _ _ _) hj
      hdls := fun b => by
        rw [St.mode_setLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_setLock, St.lk_setTree]
        show (z.2.2.1.insert ℓ (LCell.full false (d.lf ℓ))).val ℓ' =
          ((σ.lk.insert ℓ LockSt.free).val ℓ').map fun s => LCell.full s.heldB (d.lf ℓ')
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' ∈ semR (d.lf ℓ') _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [Function.update_self, Views.lock_setLock_self]
          exact hpR
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e, Views.lock_setLock_of_ne _ e]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' = emp
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self] at hl
          cases hl
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e]
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_setLock, St.thr_dom_setTree]
        exact h.thrD
      zD := by
        rw [supp_cell_flip hW1 hab2 hfl rfl]
        exact h.zD
      vD := (Views.supp_setLock_subset vs ℓ _).trans (Finset.insert_subset
        (h.lkD hℓd) (Finset.union_subset h.vD ((Views.supp_view_subset vs i).trans h.vD))) }

theorem step_destroy (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR Wx Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A} {ℓ : A}
    {κ' : (thrSig A S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig A S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ'))
    (hfree : σ.lk.val ℓ = some LockSt.free) :
    Successor Wx semR app Qm Spm g z D σ vs d r
      ((σ.setTree i (κ' PUnit.unit)).dropLock ℓ)
      ((vs.setView i (vs.view i ⊔ vs.lock ℓ)).dropLock ℓ) m := by
  have hW1 : NomSepAlg.W1 A (CMem A Fam) := cmem_w1
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.node ht
  have hv' : ℓ = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨Rf, p₀, hjp, hgo⟩ := (hs.unfold.old xOld_of_thr).destroy ℓ κ rfl
  have hℓd : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hfree
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd)
    (by simp) h.prod
  have hz : z.2.2.1.val ℓ = some (LCell.full false (d.lf ℓ)) := h.cell_of hfree
  have hz' := cell_full_sub (Sub.trans ⟨p₀, hjp⟩ ⟨E, join_comm hjE⟩)
  have hfml : Rf = d.lf ℓ := congrArg LCell.fml (Option.some.inj (hz'.symm.trans hz))
  have hpR : d.lp ℓ ∈ semR Rf (vs.lock ℓ) := by
    rw [hfml]
    exact h.free ℓ hfree
  obtain ⟨w, hw1, hw2⟩ := join_assoc (join_comm hjp) hjE
  obtain rfl : w = _ := join_cancel (join_comm hw2) (join_cell_erase hz')
  obtain ⟨p', hp1, hp2⟩ := join_assoc' hw1 hje
  have hsafe := hgo _ _ hpR p' hp1
  have hD : D ⊆ D ∪ supp (d.lp ℓ) ∪ supp (vs.lock ℓ) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, d.setThr i (κ PUnit.unit) p', (z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2), r, hD, ?_, valid,
    fun _ _ _ => rfl, ?_, .keep ?_⟩
  swap
  · refine .keep (Accounting.Proofs.take hi hfree fun a _ u => ?_)
    rw [Accounting.Proofs.mass_add a u hp1]
    exact add_le_add (Accounting.Proofs.mass_sub a u ⟨_, join_comm hjp⟩)
      (le_add_of_nonneg_right (Accounting.Proofs.right_nonneg ..))
  swap
  · refine take_lock (p := p') hi (by rw [St.threads_dropLock, St.threads_setTree]) rfl ?_ ?_
    · intro k hk ne
      rw [St.lk_dropLock, St.lk_setTree, FMap.dom_erase]
      exact ⟨Finset.mem_erase.2 ⟨ne, hk⟩, rfl⟩
    · intro l share
      apply (share_join hp1 l).2
      exact share.imp_left (fun s => ((share_join hjp l).1 s).resolve_right (fun ne => ne rfl))
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).dropLock ℓ) =
            (wslots σ).erase (WSlot.lock ℓ) := by
          unfold wslots
          rw [St.threads_dropLock, St.lk_dropLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_erase]
          ext s
          cases s <;> simp
        rw [e1, WData.part_setThr]
        have := BigJoin.del2 (d.part g (.lock ℓ)) (thr_mem_wslots.2 hi) (by simp) he hp2
        rwa [Function.update_eq_self] at this
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_dropLock] at hj
        exact h.tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_dropLock, St.threads_setTree] at hj
        rw [Views.view_dropLock]
        exact h.safe_thr hQm hSpm hD hsafe (Views.view_setView_self _ _ _) j
          (fun e => Views.view_setView_of_ne _ e _) hj
      hdls := fun b => by
        rw [St.mode_dropLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_dropLock, St.lk_setTree]
        show (z.2.2.1.erase ℓ).val ℓ' = _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_erase_self, FMap.val_erase_self]
          rfl
        · rw [FMap.val_erase_of_ne _ e, FMap.val_erase_of_ne _ e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_dropLock, St.lk_setTree] at hl
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_erase_self] at hl
          cases hl
        · rw [FMap.val_erase_of_ne _ e] at hl
          rw [Views.lock_dropLock_of_ne _ e, Views.lock_setView]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_dropLock, St.lk_setTree] at hl
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_erase_self] at hl
          cases hl
        · rw [FMap.val_erase_of_ne _ e] at hl
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_dropLock, St.thr_dom_setTree]
        exact h.thrD.trans hD
      zD := by
        have := part_W1 hW1 _ _ _ (join_cell_erase (W := (CMem A Fam)) hz')
        exact (Finset.subset_union_left.trans (le_of_eq this.symm)).trans (h.zD.trans hD)
      vD := ((Views.supp_dropLock_subset _ _).trans (Views.supp_setView_subset vs i _)).trans
        (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hsafe.supp_view)
          ((h.supp_thr hi).trans hD)) }

end SSA.AtomicVisibility.Proofs
