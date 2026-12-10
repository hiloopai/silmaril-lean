module

public import Silmaril.Numeric.Expansion.Linear.Scale.Defs
import Silmaril.Numeric.Expansion.Linear.Thms
import Silmaril.Numeric.Expansion.Integration.Packed.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Shape

/-! Remove order and output validation without changing any result bits. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed (bands Finite IsZero isZero_iff fits)
open Silmaril.Numeric.Expansion.Linear Silmaril.Numeric.Expansion.Linear.Scale

variable {o : Ops Binary64} {f : Fast Binary64} {a q : Binary64} {xs zs : List Binary64}

theorem withoutZeros_spec (b : Backend o) (hf : ∀ x ∈ xs, Finite x) (hd : Disjoint o bands xs) :
    Normal o bands (withoutZeros xs) ∧ value o (withoutZeros xs) = value o xs := by
  induction xs with
  | nil => simp [withoutZeros, Normal, value]
  | cons x xs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨hn, hv⟩ := ih (fun y hy => hf y (by simp [hy])) ht
    have hz : IsZero x ↔ o.val x = 0 := by rw [b.observe]; exact isZero_iff (hf x (by simp))
    by_cases hx : IsZero x
    · rw [show withoutZeros (x :: xs) = withoutZeros xs by simp [withoutZeros, hx]]
      exact ⟨hn, by rw [value, hz.mp hx, zero_add, hv]⟩
    · rw [show withoutZeros (x :: xs) = x :: withoutZeros xs by simp [withoutZeros, hx]]
      have hne : o.val x ≠ 0 := mt hz.mpr hx
      refine ⟨⟨by simpa only [List.forall_mem_cons] using And.intro hne hn.1,
        List.pairwise_cons.mpr ⟨?_, hn.2⟩⟩, by rw [value, value, hv]⟩
      exact fun y hy => hh y (List.mem_filter.mp hy).1 hne (hn.1 y hy)

private theorem pass_eq_raw (h : OrderedFrom o f a q xs) :
    passFrom? o f a q xs = scaleFrom? o f a q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [passFrom?, scaleFrom?]
    cases hp : o.twoProduct x a with
    | none => rfl
    | some p =>
      simp only [bind, Option.bind]
      cases ht : o.twoSum q p.lo with
      | none => rfl
      | some t =>
        obtain ⟨ho, hn⟩ := h p t hp ht
        simp only [call?, ho, ↓reduceIte]
        cases hu : f p.hi t.hi with
        | none => rfl
        | some u => simp only [ih (hn u hu)]

theorem run_eq_raw (b : Backend o) (g : Ordered f) (ha : Finite a) (hn : Normal o bands xs) :
    run? o f xs a = scaleRaw? o f xs a := by
  have hf : Fits o bands := by unfold Fits; rw [b.observe]; exact fits
  have ho := ordered_steps (a := a) b g hn
  unfold run?
  rw [ite_eq_left ⟨ha, valid_iff.mpr (normal_shape hf hn)⟩]
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [scaleRaw?]
    cases hp : o.twoProduct x a with
    | none => rfl
    | some p => simp only [bind, Option.bind, pass_eq_raw (ho p hp)]

theorem run_eq_checked (b : Backend o) (g : Ordered f) :
    run? o f xs a = if Finite a then Linear.scale? o f bands .normal xs a else none := by
  by_cases ha : Finite a
  · rw [ite_eq_left ha]
    cases h : valid o bands .normal xs with
    | false => simp [run?, Linear.scale?, h]
    | true =>
      have hs := valid_iff.mp h
      rw [run_eq_raw b g ha (shape_normal hs), checked_eq_raw b g (by decide) hs]
  · simp [run?, ha]

theorem run_spec (b : Backend o) (g : Ordered f) (h : run? o f xs a = some zs) :
    value o zs = value o xs * o.val a ∧ zs.length ≤ 2 * xs.length ∧ Normal o bands zs ∧
      (Shape o bands .nonadjacent xs → Shape o bands .nonadjacent zs) := by
  rw [run_eq_checked b g] at h
  split at h <;> try contradiction
  obtain ⟨_, hr, hz⟩ := scale_iff.mp h
  have s : SumExact o := by
    intro x y p hp
    rw [b.observe, (b.sum _ _ _ hp).tail, add_sub_cancel]
  have m : ProductExact o := by
    intro x y p hp
    rw [b.observe, (b.product _ _ _ hp).tail, add_sub_cancel]
  have e : FastExact o f := by
    intro x y p ho hp
    rw [b.observe] at ho ⊢
    rw [(g _ _ _ ho hp).tail, add_sub_cancel]
  exact ⟨scaleRaw_value s m e hr, scaleRaw_length hr, shape_normal hz,
    fun hs => raw_shape b g (by decide) hs hr⟩

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale
