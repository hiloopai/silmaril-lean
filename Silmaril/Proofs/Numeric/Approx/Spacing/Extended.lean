module

public import Silmaril.Numeric.Approx.Spacing.Defs
import Silmaril.Proofs.Numeric.Approx.Spacing.Radix
import Silmaril.Proofs.Numeric.Approx.Spacing.Carriers

public section

namespace Silmaril.Proofs.Numeric.Approx.Spacing

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Spacing

variable (g : Radix) {x y : ℚ}

theorem maximum : g.Contains g.maxFinite :=
  fits g (show g.limit - 1 < g.limit by have := sizes g; omega) (range_exp g) le_rfl

theorem embed_le (h : x ≤ y) : Extended.finite x ≤ Extended.finite y :=
  WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h)

theorem embed_adj (h : Adjacent g.Contains x y) :
    Adjacent g.ExtendedContains (Extended.finite x) (Extended.finite y) := by
  refine ⟨h.1, h.2.1, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h.2.2.1), ?_⟩
  rintro (_ | (_ | z)) hz
  · exact .inl bot_le
  · exact .inr le_top
  · exact (h.2.2.2 z hz).imp embed_le embed_le

theorem top_adj (hx : g.Contains x) (upper : ∀ z, g.Contains z → z ≤ x) :
    Adjacent g.ExtendedContains (Extended.finite x) ⊤ := by
  refine ⟨hx, trivial, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _), ?_⟩
  rintro (_ | (_ | z)) hz
  · exact .inl bot_le
  · exact .inr le_rfl
  · exact .inl (embed_le (upper z hz))

theorem bot_adj (hx : g.Contains x) (lower : ∀ z, g.Contains z → x ≤ z) :
    Adjacent g.ExtendedContains ⊥ (Extended.finite x) := by
  refine ⟨trivial, hx, WithBot.bot_lt_coe _, ?_⟩
  rintro (_ | (_ | z)) hz
  · exact .inl le_rfl
  · exact .inr le_top
  · exact .inr (embed_le (lower z hz))

theorem nextUp {a b : Extended ℚ} (ha : g.ExtendedContains a)
    (hb : g.nextUp? (.num a) = some b) : Adjacent g.ExtendedContains a b := by
  rcases a with _ | (_ | x)
  · rw [← Option.some.inj hb]
    exact bot_adj g (sym g _ (maximum g)) (fun _ h => (abs_le.mp h.2).1)
  · contradiction
  · change some ((g.sample x).upper.elim ⊤ Extended.finite) = some b at hb
    rw [← Option.some.inj hb]
    have h := (sample_correct g ha).2.2.2
    rw [sample_value] at h
    cases he : (g.sample x).upper with
    | none => rw [he] at h; exact top_adj g ha h
    | some y => rw [he] at h; exact embed_adj g h

theorem nextDown {a b : Extended ℚ} (ha : g.ExtendedContains a)
    (hb : g.nextDown? (.num a) = some b) : Adjacent g.ExtendedContains b a := by
  rcases a with _ | (_ | x)
  · contradiction
  · rw [← Option.some.inj hb]
    exact top_adj g (maximum g) (fun _ h => (abs_le.mp h.2).2)
  · change some ((g.sample x).lower.elim ⊥ Extended.finite) = some b at hb
    rw [← Option.some.inj hb]
    have h := (sample_correct g ha).2.2.1
    rw [sample_value] at h
    cases he : (g.sample x).lower with
    | none => rw [he] at h; exact bot_adj g ha h
    | some y => rw [he] at h; exact embed_adj g h

end Silmaril.Proofs.Numeric.Approx.Spacing
