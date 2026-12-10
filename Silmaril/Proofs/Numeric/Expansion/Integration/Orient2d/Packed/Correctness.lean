module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Packed.Defs
import Silmaril.Numeric.Expansion.Integration.Orient2d.Thms
import Silmaril.Numeric.Expansion.Integration.Packed.Thms

/-! Discharge the transform laws and read the sign of a normal binary64 expansion. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Orient2d.Packed

open Silmaril.Numeric.Ieee754 (Binary64)
open Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Orient2d
open Silmaril.Numeric.Expansion.Orient2d.Packed
open Predicate.Packed (Point64)

theorem backend_laws (mode : ProductMode) : Laws (backend mode) := by
  cases mode with
  | split =>
    exact ⟨fun _ _ _ h => by cases h; rfl, Integration.Packed.val_neg,
      Integration.Packed.val_zero, Integration.Packed.sumExact, Integration.Packed.productExact,
      Integration.Packed.sumSeparated, Integration.Packed.fits⟩
  | fused =>
    exact ⟨fun _ _ _ h => by cases h; rfl, Integration.Packed.val_neg,
      by simpa only [backend, Integration.Packed.fusedOps] using Integration.Packed.val_zero,
      Integration.Packed.fused_sumExact,
      Integration.Packed.fused_productExact, Integration.Packed.fused_sumSeparated,
      Integration.Packed.fused_fits⟩

variable {mode : ProductMode} {a b c : Point64} {r : Result Binary64}

private theorem any_const {α : Type} (x : Option α) (b : Bool) :
    x.any (fun _ => b) = (x.isSome && b) := by cases x <;> simp

theorem differences_accept_iff (mode : ProductMode) (a b c : Point64) :
    (differences? (backend mode) a b c).isSome ↔
      TranslationOK a.x c.x ∧ TranslationOK a.y c.y ∧
      TranslationOK b.x c.x ∧ TranslationOK b.y c.y := by
  have hs : (backend mode).ops.twoSum = Integration.Packed.ops.twoSum := by cases mode <;> rfl
  unfold differences?
  rw [hs]
  simp only [backend, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.isSome_bind,
    Option.isSome_some, any_const, Bool.and_eq_true, and_true, Integration.Packed.sum_accept_iff,
    Integration.Packed.finite_neg, TranslationOK]

private theorem sign_eq {xs : List Binary64}
    (hn : Normal Integration.Packed.ops Integration.Packed.bands xs) :
    Integration.Packed.sign xs = Orient2d.sign
      (Integration.Packed.ops.val (leading Integration.Packed.ops xs)) := by
  obtain ⟨hl, hg, _⟩ := Integration.Packed.leading_sign hn
  simp only [Integration.Packed.sign_eq hn, Orient2d.sign, hl, hg]

theorem expand_spec (h : expand? (backend mode) a b c = some r) :
    Normal Integration.Packed.ops Integration.Packed.bands r.words ∧
    (∀ x ∈ r.words, Filter.Finite x) ∧ r.words.length ≤ r.stage.limit ∧
    (r.stage = .full → value Integration.Packed.ops r.words = Predicate.determinant a b c) ∧
    Integration.Packed.sign r.words = Predicate.orientation a b c := by
  obtain ⟨_, hd, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hx, hy, hu, hv⟩ := (differences_accept_iff mode a b c).mp (by rw [hd]; rfl)
  have ha : a.Finite := ⟨hx.1, hy.1⟩
  have hb : b.Finite := ⟨hu.1, hv.1⟩
  have hc : c.Finite := ⟨hx.2.1, hy.2.1⟩
  obtain ⟨hn, hl, hv, hs⟩ := Orient2d.expand_spec (backend_laws mode) ha hb hc h
  have hn' : Normal Integration.Packed.ops Integration.Packed.bands r.words := by
    cases mode <;> exact hn
  refine ⟨hn', fun _ hx => Integration.Packed.normal_finite hn' hx, hl, ?_, ?_⟩
  · cases mode with
    | split => exact hv
    | fused => simpa only [backend, Integration.Packed.fused_value] using hv
  · rw [sign_eq hn']
    cases mode <;> exact hs

theorem refine_sound (mode : ProductMode) : Predicate.Sound (Packed.refine mode) := by
  intro a b c s _ _ _ h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (expand_spec hr).2.2.2.2

theorem orient2d_path (mode : ProductMode) (a b c : Point64) :
    (Packed.orient2d mode a b c).map Predicate.Answer.path =
      if a.Finite ∧ b.Finite ∧ c.Finite then
        if (Predicate.Packed.filter? a b c).isSome then some .filter
        else if (expand? (backend mode) a b c).isSome then some .refinement else some .exact
      else none := by
  unfold Packed.orient2d Predicate.Packed.orient2dWith Packed.refine
  by_cases h : a.Finite ∧ b.Finite ∧ c.Finite
  · rw [ite_eq_left h, ite_eq_left h]
    cases Predicate.Packed.filter? a b c <;> cases expand? (backend mode) a b c <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

end Silmaril.Proofs.Numeric.Expansion.Orient2d.Packed
