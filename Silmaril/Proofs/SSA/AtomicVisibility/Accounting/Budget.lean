module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Locks
public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Compatible
public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Reserve

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {MC : Machine A (S.withView A) (CMem A Fam)}
  {MB : Beside M MC} {E : XFam A S (CMem A Fam) Fml} {Wx : WExt MB E}

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {g : APart A Fam Fml} {w w' : Assignment A Fam Fml X S}
  {l : A} {t : ℕ} {h : Hist A} {ρ : APart A Fam Fml}

/-- Same product and reserve, independently of the action signature. -/
abbrev Aligned (Wx : WExt MB E) (semR : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (Qm : RPostQ A (CMem A Fam) Fml X) (Spm : RPostS A (CMem A Fam) Fml)
    (g : APart A Fam Fml) (w : Assignment A Fam Fml X S) : Prop :=
  Good MB semR Wx Qm Spm g w.known w.cfg.1 w.cfg.2 w.mem w.data w.whole ∧
    w.reserve.Valid semR app w.data.x w.whole.1

@[expose] def parts (w : World A Fam Fml X) : Assignment A Fam Fml X (Atomic.asig A) :=
  ⟨w.cfg, w.mem, w.known, w.data, w.whole, w.reserve⟩

/-- The amount outside this deposit that can still read the message. -/
@[expose] noncomputable def amount (a : A) (u : Axis Fam Fml) (l : A) (t : ℕ)
    (w : Assignment A Fam Fml X S) : ℚ :=
  circulating a u l t w.cfg.1 w.cfg.2 w.data + stored a u l t w.reserve

theorem thread_le {i : Thr A} (hi : i ∈ w.cfg.1.threads) (low : (w.cfg.2.view i).ts l ≤ t)
    (a : A) (u : Axis Fam Fml) : mass a u (w.data.pt i) ≤ amount a u l t w := by
  unfold amount circulating stored
  have ht := Finset.single_le_sum
    (fun j _ => (below_bounds l t (w.cfg.2.view j) (mass_nonneg a u (w.data.pt j))).1) hi
  rw [below, ite_eq_left low] at ht
  refine ht.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => lock_nonneg a u l t k)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)))
  exact (below_bounds l t _ (mass_nonneg ..)).1

theorem at_sub (fit : Aligned Wx semR app Qm Spm g w) (hk : l ∈ w.reserve.locs) :
    Sub (w.reserve.part l) w.whole := by
  obtain ⟨_, _, j⟩ := fit.2.1.take hk
  obtain ⟨_, _, k⟩ := fit.1.prod.take ext_mem_wslots
  exact Sub.trans ⟨_, join_comm j⟩ ⟨_, join_comm k⟩

theorem known_sub (fit : Aligned Wx semR app Qm Spm g w) (sub : Sub ρ w.whole) :
    supp (𝔸 := A) ρ ⊆ w.known := by
  obtain ⟨f, j⟩ := sub
  have h := fit.1.zD
  rw [part_W1 cmem_w1 _ _ _ j] at h
  exact Finset.subset_union_right.trans h

private theorem total (fit : Aligned Wx semR app Qm Spm g w) (a : A) (u : Axis Fam Fml) :
    (∑ i ∈ w.cfg.1.threads, mass a u (w.data.pt i)) +
      (∑ k ∈ w.cfg.1.lk.dom, mass a u (w.data.lp k)) + mass a u w.data.x ≤ mass a u w.whole := by
  have j := mass_sum a u fit.1.prod
  unfold wslots at j
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro b hb hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
      simp at hc),
    Finset.sum_image (fun _ _ _ _ h => WSlot.thr.inj h),
    Finset.sum_image (fun _ _ _ _ h => WSlot.lock.inj h)] at j
  simp only [WData.part] at j
  linarith [mass_nonneg a u g]

private theorem bonus (fit : Aligned Wx semR app Qm Spm g w) (a : A) (u : Axis Fam Fml) :
    mass a u w.whole +
      (∑ k ∈ w.cfg.1.lk.dom, if w.cfg.1.lk.val k = some .free then right a u k else 0) ≤
        capacity a u w.whole := by
  classical
  by_cases hu : u = .held
  · subst u
    by_cases hf : w.cfg.1.lk.val a = some .free
    · have z := fit.1.cell_of hf
      rw [Finset.sum_eq_single a (fun k _ ne => by simp [right, Ne.symm ne])
        (fun out => (out (FMap.mem_dom_of_eq_some hf)).elim)]
      simp [hf, right, mass, z, LockSt.heldB, capacity]
    · rw [Finset.sum_eq_zero (fun k _ => by
        by_cases e : a = k
        · subst k; simp [hf]
        · simp [right, e])]
      simp only [capacity, ↓reduceIte, add_zero, mass]
      cases w.whole.2.2.1.val a
      · exact zero_le_one
      · simp only [Option.elim_some]
        split <;> simp
  · simp [capacity, right, hu]

/-- Start the budget when a message is the last one. Its part is
physically separated from every slot counted on the left. -/
theorem budget (fit : Aligned Wx semR app Qm Spm g w) (hl : l ∈ w.reserve.locs)
    (sub : Sub ρ (w.reserve.part l)) (a : A) (u : Axis Fam Fml) :
    amount a u l t w + mass a u ρ ≤ capacity a u w.whole := by
  have ht := Finset.sum_le_sum (s := w.cfg.1.threads)
    (fun j _ => (below_bounds l t (w.cfg.2.view j) (mass_nonneg a u (w.data.pt j))).2)
  have hr := Finset.sum_le_sum (s := w.reserve.locs.erase l)
    (fun k _ => (below_bounds l t (publication w.reserve k) (mass_nonneg a u (w.reserve.part k))).2)
  let f := fun k => if w.cfg.1.lk.val k = some .free then right a u k else 0
  have pos : ∀ k, 0 ≤ f k := by
    intro k
    unfold f
    split <;> first | apply right_nonneg | exact le_rfl
  have hk := Finset.sum_le_sum (s := w.cfg.1.lk.dom)
    (fun k _ => (below_bounds l t (w.cfg.2.lock k) (add_nonneg (mass_nonneg a u (w.data.lp k)) (pos k))).2)
  rw [Finset.sum_add_distrib] at hk
  have hbig := mass_sum a u fit.2.1
  rw [← Finset.sum_erase_add _ _ hl] at hbig
  unfold amount circulating stored
  dsimp only [f] at hk
  linarith [mass_sub a u sub, total fit a u, bonus fit a u]

end SSA.AtomicVisibility.Accounting.Proofs
