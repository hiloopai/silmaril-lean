module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Pool

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {σ : St A S X} {vs : Views A} {d : WData A S (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml} {D : Finset A} {i : Thr A} {k : A}
  {c : Tree (thrSigF A Fml S).R X} {p q : APart A Fam Fml}

theorem lock_nonneg (a : A) (u : Axis Fam Fml) (l : A) (t : ℕ) (k : A) :
    0 ≤ below l t (vs.lock k)
      (mass a u (d.lp k) + if σ.lk.val k = some .free then right a u k else 0) := by
  apply (below_bounds l t _ ?_).1
  exact add_nonneg (mass_nonneg ..) (by split <;> first | apply right_nonneg | exact le_rfl)

omit [Infinite A] in
private theorem insert_le {s : Finset A} (f g : A → ℚ) (pos : 0 ≤ g k)
    (eq : ∀ j, j ≠ k → f j = g j) : (∑ j ∈ insert k s, f j) ≤ (∑ j ∈ s, g j) + f k := by
  by_cases h : k ∈ s
  · rw [Finset.insert_eq_of_mem h, delta h f g (fun j _ => eq j)]
    linarith
  · rw [Finset.sum_insert h, Finset.sum_congr rfl (fun j hj => eq j (fun e => h (e ▸ hj)))]
    exact le_of_eq (add_comm ..)

theorem put (hi : i ∈ σ.threads)
    (split : ∀ a ∈ D, ∀ u, mass a u p + (mass a u q + right a u k) ≤ mass a u (d.pt i)) :
    ∀ a ∈ D, ∀ u l t, circulating a u l t ((σ.setTree i (Tree.forget c)).setLock k .free)
      (vs.setLock k (vs.view i)) ((d.setThr i c p).setLp k q) ≤ circulating a u l t σ vs d := by
  intro a ha u l t
  simp only [circulating, St.threads_setLock, St.threads_setTree, St.lk_setLock, St.lk_setTree,
    FMap.dom_insert, Views.view_setLock, WData.setThr, WData.setLp]
  rw [delta hi _ (fun j => below l t (vs.view j) (mass a u (d.pt j))) (by
    intro j _ ne
    rw [Function.update_of_ne ne]), Function.update_self]
  let f := fun j => below l t (vs.lock j)
    (mass a u (d.lp j) + if σ.lk.val j = some .free then right a u j else 0)
  refine (add_le_add_right (insert_le (k := k) _ f (lock_nonneg a u l t k) ?_) _).trans ?_
  · intro j ne
    rw [Views.lock_setLock_of_ne _ ne, Function.update_of_ne ne, FMap.val_insert_of_ne _ ne]
  · rw [Views.lock_setLock_self, Function.update_self, FMap.val_insert_self, ite_eq_left rfl]
    have h := below_le l t (V := vs.view i) le_rfl (mass_nonneg a u _) (split a ha u)
    rw [below_add] at h
    linarith

theorem take (hi : i ∈ σ.threads) (hk : σ.lk.val k = some .free)
    (join : ∀ a ∈ D, ∀ u, mass a u p ≤ mass a u (d.pt i) + (mass a u (d.lp k) + right a u k)) :
    ∀ a ∈ D, ∀ u l t, circulating a u l t ((σ.setTree i (Tree.forget c)).dropLock k)
      ((vs.setView i (vs.view i ⊔ vs.lock k)).dropLock k) (d.setThr i c p) ≤ circulating a u l t σ vs d := by
  intro a ha u l t
  simp only [circulating, St.threads_dropLock, St.threads_setTree, St.lk_dropLock, St.lk_setTree,
    FMap.dom_erase, Views.view_dropLock, WData.setThr]
  rw [delta hi _ (fun j => below l t (vs.view j) (mass a u (d.pt j))) (by
    intro j _ ne
    rw [Views.view_setView_of_ne _ ne, Function.update_of_ne ne]),
    Views.view_setView_self, Function.update_self]
  let f := fun j => below l t (vs.lock j)
    (mass a u (d.lp j) + if σ.lk.val j = some .free then right a u j else 0)
  rw [Finset.sum_congr (s₁ := σ.lk.dom.erase k) (g := f) rfl (by
    intro j hj
    have ne := (Finset.mem_erase.1 hj).1
    rw [Views.lock_dropLock_of_ne _ ne, Views.lock_setView, FMap.val_erase_of_ne _ ne])]
  have s := Finset.sum_erase_add _ f (FMap.mem_dom_of_eq_some hk)
  dsimp only [f] at s ⊢
  rw [hk, ite_eq_left rfl] at s
  have pos := add_nonneg (mass_nonneg a u (d.lp k)) (right_nonneg a u k)
  have h := below_le l t (V := vs.view i ⊔ vs.lock k) le_rfl
    (add_nonneg (mass_nonneg a u _) pos) (join a ha u)
  rw [below_add] at h
  have x := below_le l t (RA.View.le_sup_left (vs.view i) (vs.lock k))
    (mass_nonneg a u (d.pt i)) le_rfl
  have y := below_le l t (RA.View.le_sup_right (vs.view i) (vs.lock k)) pos le_rfl
  linarith

theorem acquire (hi : i ∈ σ.threads) (hk : σ.lk.val k = some .free)
    (join : ∀ a ∈ D, ∀ u, mass a u p ≤ mass a u (d.pt i) + (mass a u (d.lp k) + right a u k)) :
    Flow D σ vs d r ((σ.setTree i (Tree.forget c)).setLock k .held)
      ((vs.setView i (vs.view i ⊔ vs.lock k)).dropLock k) ((d.setThr i c p).setLp k emp) r := by
  refine .keep fun a ha u l t => le_trans (le_of_eq ?_) (take (c := c) hi hk join a ha u l t)
  simp only [circulating, St.threads_dropLock, St.threads_setLock, St.lk_dropLock, St.lk_setLock,
    St.lk_setTree, FMap.dom_insert, FMap.dom_erase, WData.setLp,
    Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hk)]
  congr 1
  rw [← Finset.sum_erase_add _ _ (FMap.mem_dom_of_eq_some hk), Function.update_self,
    FMap.val_insert_self, mass_emp]
  simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, add_zero, below, ite_self]
  apply Finset.sum_congr rfl
  intro j hj
  have ne := (Finset.mem_erase.1 hj).1
  simp only [Function.update_of_ne ne, FMap.val_insert_of_ne _ ne, FMap.val_erase_of_ne _ ne]

end SSA.AtomicVisibility.Accounting.Proofs
