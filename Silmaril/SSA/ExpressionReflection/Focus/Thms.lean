module

public import Silmaril.SSA.ExpressionReflection.Focus.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Focus

/-! Evaluation order without leaving the original expression fragment. -/

public section

namespace SSA.ExpressionReflection

open LexEquations Tm

variable {S : Sig} {Γ Δ : Ctx S} {A B C : S.Ty} {F : Fragment} {a b : Tm S .imp Γ A}

theorem focus_ren (h : Focus a) (ρ : Ren Γ Δ) : Focus (a.ren ρ) :=
  Proofs.focus_ren h ρ

theorem focus_let (h : Focusable F a) {k : Tm S .imp (A :: Γ) B} (l : Focusable F k) :
    Focusable F (.let_ a k) :=
  Proofs.focus_let h l

/-- Normalize evaluation order in either loop-free expression theory. -/
theorem focus (a : Tm S .imp Γ A) (h : F.fits a) (hn : F ≠ .iter) : Focusable F a :=
  Proofs.focus a h hn

end SSA.ExpressionReflection
