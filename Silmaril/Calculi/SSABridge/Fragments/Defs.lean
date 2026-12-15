module

public import Silmaril.Calculi.SSABridge.Defs
public import Silmaril.SSA.Isotope.LetParIter.Defs

/-! # LetCase and LetParIter translations of Neel Krishnaswami's λ_iter -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetCase.LocallyNameless (Tm)

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}

/-- Pure λ_iter terms have no feedback. Translate them directly in the case grammar. -/
def toCase {Γ : SSA.Ctx S} {A : S.Ty} : SSA.Tm S .pure Γ A → Tm Empty (Op S) Γ.length
  | .var x => .bv (index x)
  | .pop p a => .op (.pure p) (toCase a)
  | .let_ a b => .let₁ (toCase a) (toCase b)
  | .unit => .unit
  | .pair a b => .pair (toCase a) (toCase b)
  | .letpair a b => .let₂ (toCase a) (toCase b)
  | .inl a => .inl (toCase a)
  | .inr a => .inr (toCase a)
  | .case a b c => .case (toCase a) (toCase b) (toCase c)
  | .abort a => .abort (toCase a)

/-- Translate a substitution of pure terms in the smaller grammar. -/
def caseSubst (σ : SSA.Subst Γ Δ) : Fin Γ.length → Tm Empty (Op S) Δ.length :=
  slots fun _ x => toCase (σ x)

/-- The sequential inclusion keeps the observable order of pair components. -/
def toParIter (a : SSA.Tm S ε Γ A) : Isotope.LetParIter.Tm Empty (Op S) Γ.length :=
  Isotope.LetParIter.embed (toIter a)

/-- Typing evidence also determines the parallel grammar's monadic interpretation. -/
def parDerivation (a : SSA.Tm S ε Γ A) :
    Isotope.Parallel.Derivation (Op S) .nil (context Γ) (toParIter a) (typeCode A) :=
  Isotope.LetParIter.derivation (derivation a)

end Silmaril.Calculi.SSABridge
