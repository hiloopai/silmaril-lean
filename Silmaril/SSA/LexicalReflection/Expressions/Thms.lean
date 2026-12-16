module

public import Silmaril.SSA.LexicalReflection.Quotation.Thms
import Silmaril.Proofs.SSA.LexicalReflection.Expressions

/-! Quotation agrees with lexical expression binding and substitution. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty} {ε : Eff}

/-- Quoting a pure computation amounts to returning its value. -/
theorem quote_pure (v : Tm S .pure Γ A) : RegionEq (quote v) (ret v) :=
  Proofs.quote_pure v

/-- A loop-free expression can be bound directly, without quotation. -/
theorem quote_bind (a : Tm S ε Γ A) (k : Rgn S (A :: Γ) L)
    (ha : Fragment.paper.fits (widen a)) (hk : IsPaper k) :
    RegionEq (bindR (quote a) k) (.let_ a k) :=
  Proofs.quote_bind a k ha hk

/-- Quotation commutes with value substitution up to the paper equations. -/
theorem quote_subst (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    RegionEq (quote (a.subst σ)) ((quote a).subst σ) :=
  Proofs.quote_subst a σ

end SSA.LexicalReflection
