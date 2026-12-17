module

public import Silmaril.SSA.AtomicVisibility.Accounting.Defs

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable (a : A) (u : Axis Fam Fml) {p q z : APart A Fam Fml}

private theorem excl_add {β : Type} [Nominal A β] {x y z : FMap A (Excl β)} (j : Join x y z) :
    (if a ∈ z.dom then 1 else 0 : ℚ) =
      (if a ∈ x.dom then 1 else 0) + (if a ∈ y.dom then 1 else 0) := by
  rw [FMap.join_dom j]
  by_cases h : a ∈ x.dom
  · simp [h, Finset.disjoint_left.1 (FMap.join_excl_disjoint j) h]
  · simp [h]

private theorem option_add {β : Type} [Cell β] {x y z : Option β} (j : OJoin x y z) (f : β → ℚ)
    (add : ∀ x y z, Cell.cjoin x y z → f z = f x + f y) :
    z.elim 0 f = x.elim 0 f + y.elim 0 f := by
  cases x
  · simp [OJoin.none_left_iff.mp j]
  cases y
  · simp [OJoin.none_right_iff.mp j]
  obtain ⟨w, h, rfl⟩ := OJoin.some_some_iff.mp j
  exact add _ _ _ h

theorem mass_add (j : Join p q z) : mass a u z = mass a u p + mass a u q := by
  classical
  cases u with
  | heap => exact excl_add a j.1.1
  | handle => exact excl_add a j.2.1
  | run => exact excl_add a j.2.2.2
  | atomic => exact option_add (j.1.2 a) _ fun _ _ _ h => h.2.2.2.2
  | lock => exact option_add (j.2.2.1 a) _ fun _ _ _ h => h.2.2.1
  | otherAtomic Q t =>
    apply option_add (j.1.2 a)
    rintro x y z ⟨h1, h2, h3, h4, h5⟩
    simp only [h3, h4, h5, ← h1, ← h2]
    split <;> simp
  | otherLock P =>
    apply option_add (j.2.2.1 a)
    rintro x y z ⟨h1, h2, h3, _⟩
    simp only [h2, h3, ← h1]
    split <;> simp
  | held =>
    apply option_add (j.2.2.1 a)
    rintro x y z ⟨_, _, _, ne, eq⟩
    cases hx : x.held <;> cases hy : y.held <;> simp [hx, hy, eq] at ne ⊢

theorem mass_nonneg (p : APart A Fam Fml) : 0 ≤ mass a u p := by
  classical
  cases u <;> simp only [mass]
  all_goals first
    | (split <;> simp)
    | (cases p.1.2.val a <;> simp only [Option.elim_none, Option.elim_some] <;>
      first | exact le_rfl | exact (ACell.pos _).le | (split <;> first | exact le_rfl | exact (ACell.pos _).le))
    | (cases p.2.2.1.val a <;> simp only [Option.elim_none, Option.elim_some] <;>
      first | exact le_rfl | exact (LCell.pos _).le |
        (split <;> first | exact le_rfl | exact (LCell.pos _).le | exact zero_le_one))

theorem mass_emp : mass a u (emp : APart A Fam Fml) = 0 := by
  have h := mass_add a u (join_emp (emp : APart A Fam Fml))
  linarith

theorem mass_sub (j : Sub p q) : mass a u p ≤ mass a u q := by
  obtain ⟨r, h⟩ := j
  rw [mass_add a u h]
  exact le_add_of_nonneg_left (mass_nonneg a u r)

theorem mass_sum {ι : Type} [DecidableEq ι] {f : ι → APart A Fam Fml} {s : Finset ι}
    (j : BigJoin f s z) : (∑ i ∈ s, mass a u (f i)) = mass a u z := by
  induction j with
  | empty => simp [mass_emp]
  | insert out _ join ih => rw [Finset.sum_insert out, ih, mass_add a u join]

variable {k : A}

theorem hpt_mass (h h' : Hist A) :
    mass a u (hpt Fam Fml k h) = mass a u (hpt Fam Fml k h') := by
  cases u <;> rfl

theorem hpt_fresh (ne : a ≠ k) (h : Hist A) : mass a u (hpt Fam Fml k h) = 0 := by
  cases u <;> simp [mass, hpt, ne]

theorem acell_fresh (ne : a ≠ k) (c : ACell Fam) : mass a u (acell Fml k c) = 0 := by
  cases u <;> simp [mass, acell, ne]

theorem hdl_fresh (ne : a ≠ k) (P : Fml) : mass a u (hdl (CMem A Fam) k P) = 0 := by
  cases u <;> simp [mass, hdl, ne, show (emp : CMem A Fam) = (FMap.empty, FMap.empty) from rfl]

theorem cell_fresh (ne : a ≠ k) (c : LCell Fml) : mass a u (cell (CMem A Fam) k c) = 0 := by
  cases u <;> simp [mass, cell, ne, show (emp : CMem A Fam) = (FMap.empty, FMap.empty) from rfl]

theorem flag (c : LCell Fml) :
    mass a u (cell (CMem A Fam) k (c.setHeld true)) =
      mass a u (cell (CMem A Fam) k (c.setHeld false)) + right a u k := by
  classical
  by_cases h : a = k
  · subst k
    cases u <;> simp [mass, right, cell, LCell.setHeld,
      show (emp : CMem A Fam) = (FMap.empty, FMap.empty) from rfl]
  · simp [cell_fresh a u h, right, h]

end SSA.AtomicVisibility.Accounting.Proofs
