module

public import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Path

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Complete.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
open Reserve (Prepared zero)
open Reserve.Proofs (X)
open ChainEquations.Proofs (supp_push)

variable {r : R N Γ A} {γ : (model N).env Γ} {w u : Heap N} {B : Finset N} {a : (model N).ty A}
  {n : ℕ} {x y : N} {s : R N (X :: Γ) A} {t : R N (X :: X :: Γ) A}

private theorem rename (h : Path A n r γ w B a u) (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    (eq : (model N).renEnv ρ δ = γ) (sup : supp (𝔸 := N) δ ⊆ supp γ) :
    Path A n (r.ren ρ) δ w B a u := by
  induction h generalizing Δ with
  | done h hf he =>
    refine .done (Direct.rename h ρ) ?_ ?_ <;> rw [RTm.den_ren, eq] <;> assumption
  | @more Γ k t γ w C a u x hx hw _ ih =>
    have h : Path A k (t.ren ρ.lift) (δ, x) (w.set x (.num 0)) C a u :=
      ih ρ.lift _ (by rw [Model.renEnv_lift, eq]) (by
        rw [supp_push, supp_push]
        exact Finset.insert_subset_insert x sup)
    simpa only [RTm.ren, zero, Tm.ren] using Path.more (fun h => hx (sup h)) hw h

private theorem swap (h : Path A n t ((γ, y), x) w B a u) :
    Path A n (t.ren Ren.swap) ((γ, x), y) w B a u := by
  refine rename h Ren.swap _ (Model.renEnv_swap ..) ?_
  rw [supp_push (Γ := X :: Γ) (γ, x) y, supp_push (Γ := X :: Γ) (γ, y) x,
    supp_push γ x, supp_push γ y, Finset.insert_comm]

theorem pop (h : Path A (n + 1) (.op .alloc zero s) γ w B a u) :
    ∃ x C, B = insert x C ∧ x ∉ supp γ ∧ x ∉ supp w ∧ Path A n s (γ, x) (w.set x (.num 0)) C a u := by
  cases h with
  | more hg hw ht => exact ⟨_, _, rfl, hg, hw, ht⟩

theorem excludes (h : Path A n s (γ, x) w B a u) : x ∉ B := by
  have e := (Finset.disjoint_union_right.mp (size h).1).1
  rw [supp_push] at e
  exact (Finset.disjoint_insert_right.mp e).1

-- Select x from deeper in the program and commute it over y.
theorem expose (hy : y ∉ supp γ) (hw : y ∉ supp w) (ne : y ≠ x)
    (h : Path A n t ((γ, y), x) ((w.set y (.num 0)).set x (.num 0)) B a u) :
    Path A (n + 1) (.op .alloc zero (t.ren Ren.swap)) (γ, x) (w.set x (.num 0)) (insert y B) a u := by
  refine .more ?_ ?_ ?_
  · rw [supp_push]
    simp [ne, hy]
  · have e := Heap.supp_set_subset w x (.num 0)
    rw [Val.supp_num, Finset.union_empty] at e
    exact fun hv => (Finset.mem_insert.mp (e hv)).elim ne hw
  rw [Heap.set_comm _ ne] at h
  exact swap h

end SSA.TypedCompleteness.Complete.Proofs
