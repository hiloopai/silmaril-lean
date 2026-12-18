module

import Silmaril.SSA.KrishnaswamiCurrent.Thms
import Silmaril.SSA.KrishnaswamiSplitTransitions.Thms

/-! Silmaril tests of Neel Krishnaswami's numeral simplifier with both forms
of the optional location. The source check also runs these on Lean 4.34. -/

namespace SSA.SplitMacro

theorem numeral {Γ Δ : Ctx SSA.Std.sigD16} (ρ : Ren Γ Δ) (n : Nat) :
    (SSA.Std.numTD16 n).ren ρ = SSA.Std.numTD16 n := by
  lg_simp

theorem numeralAt {Γ Δ : Ctx SSA.Std.sigD16} (ρ : Ren Γ Δ) (n m : Nat)
    (h : (SSA.Std.numTD16 n).ren ρ = SSA.Std.numTD16 m) :
    SSA.Std.numTD16 (Γ := Δ) n = SSA.Std.numTD16 m := by
  lg_simp at h
  exact h

end SSA.SplitMacro
