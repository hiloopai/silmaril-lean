module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Defs
import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Nom Ref

variable {X : Type} [Nominal ℕ X] {n i : ℕ} {x : X}

abbrev Small (i : ℕ) (x : X) := supp (𝔸 := ℕ) x ⊆ Finset.range i

theorem small_mono (h : i ≤ n) (s : Small i x) : Small n x := s.trans (Finset.range_mono h)

theorem small_pair {Y : Type} [Nominal ℕ Y] {y : Y} (a : Small i x) (b : Small i y) :
    Small i (x, y) := by
  rw [Small, supp_prod]
  exact Finset.union_subset a b

/-- Fit a ghost witness below the current clock without disturbing any
of the names in the protected set. -/
theorem fit (D : Finset ℕ) (x : X) (hd : D ⊆ Finset.range i)
    (hi : D.card + (supp (𝔸 := ℕ) x).card ≤ i) :
    ∃ π : FinPerm ℕ, (∀ a ∈ D, π a = a) ∧ Small i (π • x) := by
  classical
  let s := supp (𝔸 := ℕ) x \ D
  let t := Finset.range i \ D
  have le : Fintype.card s ≤ Fintype.card t := by
    have h : s.card ≤ (supp (𝔸 := ℕ) x).card := Finset.card_le_card Finset.sdiff_subset
    simp only [Fintype.card_coe, t, Finset.card_sdiff_of_subset hd, Finset.card_range]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let f := fun a => if h : a ∈ s then (e ⟨a, h⟩).val else a
  have mem (a) (h : a ∈ s) : f a ∈ t := by
    simp only [f, dite_eq_left h]
    exact (e ⟨a, h⟩).property
  have inj : Set.InjOn f s := by
    intro a ha b hb he
    change a ∈ s at ha
    change b ∈ s at hb
    simp only [f, dite_eq_left ha, dite_eq_left hb] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  obtain ⟨π, moved, rest⟩ := exists_perm_extend s f inj
  have fix (a) (h : a ∈ D) : π a = a :=
    rest a (fun ha => (Finset.mem_sdiff.mp ha).2 h)
      (fun b hb eq => (Finset.mem_sdiff.mp (mem b hb)).2 (eq.symm ▸ h))
  refine ⟨π, fix, fun a ha => ?_⟩
  have hb := supp_smul_subset ha
  let b := π⁻¹ a
  have he : π b = a := π.toPerm.apply_symm_apply a
  rw [← he]
  by_cases h : b ∈ D
  · rw [fix b h]; exact hd h
  · have hs : b ∈ s := Finset.mem_sdiff.mpr ⟨hb, h⟩
    rw [moved b hs]
    exact (Finset.mem_sdiff.mp (mem b hs)).1

/-- A type bounds the number of names in any of its values, though
the set of all values may be infinite. -/
def width : sig.Ty → ℕ
  | .base _ => 1
  | .unit | .zero => 0
  | .prod A B | .sum A B => width A + width B

def capacity (Γ : Ctx sig) := (Γ.map width).sum

theorem size (A : sig.Ty) (x : model.ty A) : (supp (𝔸 := ℕ) x).card ≤ width A := by
  induction A with
  | base b => change (supp (𝔸 := ℕ) (x : ℕ)).card ≤ 1; rw [supp_name, Finset.card_singleton]
  | unit => rw [Std.supp_punit, Finset.card_empty]; rfl
  | zero => exact x.elim
  | prod A B ha hb =>
    obtain ⟨a, b⟩ := x
    rw [supp_prod]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (ha a) (hb b))
  | sum A B ha hb =>
    cases x with
    | inl a => rw [supp_inl]; exact (ha a).trans (Nat.le_add_right ..)
    | inr b => rw [supp_inr]; exact (hb b).trans (Nat.le_add_left ..)

theorem env_size {Γ : Ctx sig} (γ : model.env Γ) : (supp (𝔸 := ℕ) γ).card ≤ capacity Γ := by
  induction Γ with
  | nil => rw [Std.supp_punit, Finset.card_empty]; rfl
  | cons A Γ ih =>
    obtain ⟨γ, a⟩ := γ
    rw [supp_cons, Finset.union_comm]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (size A a) (ih γ))

theorem local_finite (A : sig.Ty) (n : ℕ) :
    ∃ s : Finset (model.ty A), ∀ a, Small n a → a ∈ s := by
  classical
  induction A with
  | base b =>
    refine ⟨Finset.range n, fun a h => h ?_⟩
    rw [supp_name]; exact Finset.mem_singleton_self _
  | unit => exact ⟨{.unit}, fun a _ => Finset.mem_singleton.mpr rfl⟩
  | zero => exact ⟨∅, fun a => a.elim⟩
  | prod A B ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨a ×ˢ b, ?_⟩
    rintro ⟨x, y⟩ h
    rw [Small, supp_prod, Finset.union_subset_iff] at h
    exact Finset.mem_product.mpr ⟨ha x h.1, hb y h.2⟩
  | sum A B ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨a.image Sum.inl ∪ b.image Sum.inr, ?_⟩
    rintro (x | y) h
    · rw [Small, supp_inl] at h
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, ha x h, rfl⟩)
    · rw [Small, supp_inr] at h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hb y h, rfl⟩)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
