module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Mass

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {V U : RA.View A} {x y : ℚ} (a : A) (u : Axis Fam Fml) (l : A) (t : ℕ)

omit [DecidableEq A] [Infinite A] in
theorem below_bounds (V : RA.View A) (pos : 0 ≤ x) :
    0 ≤ below l t V x ∧ below l t V x ≤ x := by
  unfold below
  split <;> simp [pos]

omit [DecidableEq A] [Infinite A] in
theorem below_add (V : RA.View A) (x y : ℚ) :
    below l t V (x + y) = below l t V x + below l t V y := by
  unfold below
  split <;> simp

omit [DecidableEq A] [Infinite A] in
theorem below_le (grow : V ≤ U) (pos : 0 ≤ y) (le : x ≤ y) :
    below l t U x ≤ below l t V y := by
  by_cases h : U.ts l ≤ t
  · simp [below, h, (grow l).trans h, le]
  · rw [below, ite_eq_right h]
    exact (below_bounds l t V pos).1

omit [Infinite A] [Nominal A Fam] [Nominal A Fml] in
theorem right_nonneg (k : A) : 0 ≤ right a u k := by
  unfold right
  split <;> simp

theorem delta {ι : Type} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (f g : ι → ℚ) (eq : ∀ j ∈ s, j ≠ i → f j = g j) :
    (∑ j ∈ s, f j) = (∑ j ∈ s, g j) - g i + f i := by
  have same : (∑ j ∈ s.erase i, f j) = ∑ j ∈ s.erase i, g j :=
    Finset.sum_congr rfl fun j hj => eq j (Finset.mem_erase.1 hj).2 (Finset.mem_erase.1 hj).1
  rw [← Finset.sum_erase_add s f hi, ← Finset.sum_erase_add s g hi, same, add_sub_cancel_right]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {σ : St A S X} {vs : Views A} {d : WData A S (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml} {D : Finset A} {i : Thr A}
  {c : Tree (thrSigF A Fml S).R X} {p p' : APart A Fam Fml}

theorem edited (hi : i ∈ σ.threads) (V : RA.View A) :
    circulating a u l t (σ.setTree i (Tree.forget c)) (vs.setView i V) (d.setThr i c p) =
      circulating a u l t σ vs d - below l t (vs.view i) (mass a u (d.pt i)) +
        below l t V (mass a u p) := by
  unfold circulating
  simp only [St.threads_setTree, St.lk_setTree, Views.lock_setView, WData.setThr]
  rw [delta hi _ (fun j => below l t (vs.view j) (mass a u (d.pt j))) ?_]
  · rw [Views.view_setView_self, Function.update_self]
    linarith
  · intro j _ ne
    rw [Views.view_setView_of_ne _ ne, Function.update_of_ne ne]

theorem base (hi : i ∈ σ.threads) (grow : vs.view i ≤ V)
    (h : ∀ a ∈ D, ∀ u, mass a u p ≤ mass a u (d.pt i)) :
    ∀ a ∈ D, ∀ u l t, circulating a u l t (σ.setTree i (Tree.forget c)) (vs.setView i V)
      (d.setThr i c p) ≤ circulating a u l t σ vs d := by
  intro a ha u l t
  rw [edited a u l t hi]
  have le := below_le l t grow (mass_nonneg a u _) (h a ha u)
  linarith

theorem detach {k : A} (h : Sub p (d.pt i)) :
    Flow D σ vs d r ((σ.setTree i (Tree.forget c)).detach k) vs (d.setThr i c p) r := by
  refine .keep fun a _ u l t => ?_
  simp only [circulating, St.threads_detach, St.lk_detach, St.threads_setTree, St.lk_setTree,
    WData.setThr]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  by_cases eq : j = i
  · subst j
    rw [Function.update_self]
    exact below_le l t le_rfl (mass_nonneg a u _) (mass_sub a u h)
  · rw [Function.update_of_ne eq]

theorem fork {k : A} {child : Tree (thrSigF A Fml S).R X} {q : APart A Fam Fml} {F : Fml}
    (hi : i ∈ σ.threads) (new : Sum.inl k ∉ σ.threads) (fresh : k ∉ D)
    (split : Join q p (d.pt i)) (handle : Join p (hdl (CMem A Fam) k F) p') :
    Flow D σ vs d r ((σ.setTree i (Tree.forget c)).addThr k (Tree.forget child))
      (vs.setView (Sum.inl k) (vs.view i))
      { (d.setThr i c p').setThr (Sum.inl k) child q with qf := Function.update d.qf k F } r := by
  refine .keep fun a ha u l t => ?_
  have ne : ∀ j ∈ σ.threads, j ≠ Sum.inl k := fun j hj eq => new (eq ▸ hj)
  simp only [circulating, St.threads_addThr, St.threads_setTree, St.lk_addThr, St.lk_setTree,
    Views.lock_setView, WData.setThr, Finset.sum_insert new, Views.view_setView_self, Function.update_self]
  rw [delta hi _ (fun j => below l t (vs.view j) (mass a u (d.pt j))) ?_]
  · rw [Views.view_setView_of_ne _ (ne i hi), Function.update_of_ne (ne i hi), Function.update_self,
      mass_add a u handle, hdl_fresh a u (k := k) (fun eq => fresh (eq ▸ ha)), add_zero,
      mass_add a u split, below_add]
    linarith
  · intro j hj ji
    rw [Views.view_setView_of_ne _ (ne j hj), Function.update_of_ne (ne j hj), Function.update_of_ne ji]

theorem joinThread {k : A} (hi : i ∈ σ.threads) (hk : Sum.inl k ∈ σ.threads) (ne : i ≠ Sum.inl k)
    (sub : Sub p (d.pt i)) (take : Join p (d.pt (Sum.inl k)) p') :
    Flow D σ vs d r ((σ.setTree i (Tree.forget c)).dropThr k)
      ((vs.setView i (vs.view i ⊔ vs.view (Sum.inl k))).dropThr k) (d.setThr i c p') r := by
  refine .keep fun a _ u l t => ?_
  simp only [circulating, St.threads_dropThr, St.threads_setTree, St.lk_dropThr, St.lk_setTree,
    Views.lock_dropThr, Views.lock_setView, WData.setThr]
  let f := fun j => below l t (vs.view j) (mass a u (d.pt j))
  rw [delta (Finset.mem_erase.2 ⟨ne, hi⟩) _ f ?_]
  · rw [Views.view_dropThr_of_ne _ ne, Views.view_setView_self, Function.update_self,
      mass_add a u take, below_add]
    have parent := below_le l t (RA.View.le_sup_left (vs.view i) (vs.view (Sum.inl k)))
      (mass_nonneg a u _) (mass_sub a u sub)
    have child := below_le l t (RA.View.le_sup_right (vs.view i) (vs.view (Sum.inl k)))
      (mass_nonneg a u (d.pt (Sum.inl k))) le_rfl
    have s := Finset.sum_erase_add _ f hk
    dsimp only [f] at s ⊢
    linarith
  · intro j hj ji
    rw [Views.view_dropThr_of_ne _ (Finset.mem_erase.1 hj).1, Views.view_setView_of_ne _ ji,
      Function.update_of_ne ji]

end SSA.AtomicVisibility.Accounting.Proofs
