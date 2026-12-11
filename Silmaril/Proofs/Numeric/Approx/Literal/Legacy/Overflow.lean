module

public import Silmaril.Numeric.Approx.Literal.Defs
import Silmaril.Numeric.Approx.Literal.Thms

/-! # The overflow test applies to the unbounded rounded magnitude -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Literal.Legacy

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

theorem overflow (l : Literal) {f : Std.BinFormat} {mode : RoundingMode} {d : Std.Datum} {fl : Flags}
    (hs : Std.RoundSpec f .afterRounding mode l.neg l.magnitude d fl) :
    (fl.overflow = true ↔ f.maxFinite < f.grid.roundMagQ mode l.neg l.magnitude) ∧
      (fl.overflow = true → d = Std.overflowResult f mode l.neg ∧ fl.inexact = true) := by
  obtain ⟨hd, hf⟩ := hs.unique (Std.roundQ_spec f .afterRounding mode l.neg l.magnitude_nonneg)
  rw [hd, hf]
  by_cases h : f.maxFinite < f.grid.roundMagQ mode l.neg l.magnitude <;> simp [Std.roundQ, h]

theorem nearest_inf_iff (l : Literal) {f : Std.BinFormat} {d : Std.Datum} {fl : Flags}
    (hs : Std.RoundSpec f .afterRounding .nearestTiesToEven l.neg l.magnitude d fl) :
    d = .inf l.neg ↔ fl.overflow = true := by
  obtain ⟨r, _, _, _, hd, hf⟩ := hs
  rw [hd, hf]
  by_cases h : f.maxFinite < r <;> simp [h, Std.overflowResult]

end Silmaril.Proofs.Numeric.Approx.Literal.Legacy
