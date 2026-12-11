module

public import Silmaril.Numeric.Approx.Spacing.Defs
public import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Proofs.Numeric.Approx.Spacing.Radix

public section

namespace Silmaril.Proofs.Numeric.Approx.Spacing

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Spacing Silmaril.Numeric.Ieee754

variable {α : Type*} [GeneralView α] [GeneralExactView α ℚ]

theorem read_iff (a : α) (q : ℚ) : read? a = some q ↔ toValue a = Value.finite q := by
  rw [← GeneralExactView.coherent (κ := ℚ) a]
  unfold read?
  rcases toGeneralExact (κ := ℚ) a with (_ | (_ | r)) | _
  · change none = some q ↔ Value.negInf = Value.finite q
    simp [Value.negInf, Value.finite]
    intro h; cases h
  · change none = some q ↔ Value.posInf = Value.finite q
    simp [Value.posInf, Value.finite]
    intro h; cases h
  · change some r = some q ↔ Value.finite r = Value.finite q
    simp
  · change none = some q ↔ WithNaN.nan = Value.finite q
    simp [Value.finite]

theorem contains_iff (g : Radix) (x : ℚ) :
    g.Contains x ↔ g.toFloating.Contains x := by
  constructor
  · rintro ⟨hr, hm⟩
    obtain ⟨m, he, hn, _⟩ := normalized g hr (abs_nonneg x)
    exact ⟨m, _, hn, (bounds g (abs_nonneg x)).1, bounded_exp g (abs_nonneg x) hm, he⟩
  · intro h
    have hm := h.magnitude_le
    obtain ⟨n, e, hn, hl, _, he⟩ := h
    exact ⟨⟨n, e, hn, hl, he⟩, hm⟩

theorem signed_abs (x : ℚ) : Std.signed (decide (x < 0)) |x| = x := by
  by_cases h : x < 0
  · simp [Std.signed, h, abs_of_neg h]
  · simp [Std.signed, h, abs_of_nonneg (le_of_not_gt h)]

theorem decimal_params (F : DecimalFormat) :
    (Radix.decimal F).limit = F.limit ∧ (Radix.decimal F).lo = F.qmin ∧
    (Radix.decimal F).hi = F.qmax := by cases F <;> decide +kernel

theorem decimal_rep (F : DecimalFormat) (x : ℚ) :
    (Radix.decimal F).Rep x ↔ ∃ n, F.Admits n ∧ n.value = x := by
  rw [Radix.Rep, (decimal_params F).1, (decimal_params F).2.1]
  constructor
  · rintro ⟨m, e, hm, he, rfl⟩
    exact ⟨⟨m, e⟩, ⟨hm, he⟩, rfl⟩
  · rintro ⟨n, ⟨hm, he⟩, rfl⟩
    exact ⟨_, _, hm, he, rfl⟩

theorem sample_value (g : Radix) (x : ℚ) : (g.sample x).value = x := by
  unfold Radix.sample
  split <;> simp [Radix.magnitude, Sample.reflect]

theorem floating_lawful [Formats.HasFormat α] [Formats.LawfulFormat α]
    (g : Radix) (hf : Formats.format α = .floating g.toFloating) :
    @Lawful α (floatingGrid g) read? := by
  have image : Image (read? (α := α)) = g.Contains := by
    funext q
    apply propext
    simp only [Image, read_iff]
    change Representable α (Value.finite q) ↔ _
    rw [Formats.rational_image, hf, contains_iff]
    rfl
  intro a
  change ((read? a).map g.sample).map Sample.value = _ ∧
    ∀ s, (read? a).map g.sample = some s → s.Correct (Image (read? (α := α)))
  cases h : read? a with
  | none => simp
  | some x =>
    have hx : Image (read? (α := α)) x := ⟨a, h⟩
    rw [image] at hx ⊢
    simp only [Option.map_some, sample_value, Option.some.injEq, true_and]
    rintro _ rfl
    exact sample_correct g hx

end Silmaril.Proofs.Numeric.Approx.Spacing
