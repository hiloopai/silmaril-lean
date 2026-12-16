module

public import Silmaril.Calculi.SSABridge.Reflection.Equations
public import Silmaril.SSA.Isotope.LetIter.Categorical.Equations.Thms

/-!
# Matching Neel Krishnaswami's λ_iter quotients to native LetIter

New Silmaril comparison. The two endpoint bounds use partiality for
iteration. The native equation relation always tests purity at `false`.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Reflection

open Isotope.LetIter.LocallyNameless

local instance : EffectIteration Bool := EffectIteration.partiality Bool

/-- A loop always has the upper effect, even if its body is pure. -/
def bound : SSA.Eff → Bool
  | .pure => false
  | .imp => true

variable {S : SSA.Sig} (ε : SSA.Eff) (Γ : SSA.Ctx S) (A : S.Ty)

/-- Extend the term model's one-input value setoid to arbitrary contexts.
At the upper effect use the original computation setoid untouched. -/
def sourceSetoid : Setoid (SSA.Tm S ε Γ A) :=
  match ε with
  | .pure => ⟨SSA.PEqv, ⟨SSA.PEqv.refl, SSA.PEqv.symm, SSA.PEqv.trans⟩⟩
  | .imp => SSA.Eqv.setoid S Γ A

abbrev SourceClass := Quotient (sourceSetoid ε Γ A)

/-- Exactly typed positional endpoints with the indicated effect bound. -/
abbrev NativeTerm :=
  Intrinsic.Term (Op S) (Isotope.Ctx.nil : Isotope.Ctx Empty _) (context Γ) (typeCode A) (bound ε)

/-- The existing native categorical equation quotient. -/
abbrev NativeClass :=
  Intrinsic.CategoricalEquations.Class (Φ := Op S) false (context Γ) (typeCode A) (bound ε)

variable {ε Γ A}

/-- Erase the intrinsic derivation and retain native typing and effect evidence. -/
def encode (a : SSA.Tm S ε Γ A) : NativeTerm ε Γ A :=
  ⟨toIter a, toIter_typed a, by
    cases ε with
    | pure => exact (toIter_pure a).hasEffect
    | imp => exact HasEffect.top _⟩

/-- Form the native class, with the original purity threshold at either bound. -/
abbrev nativeClass (t : NativeTerm ε Γ A) : NativeClass ε Γ A :=
  Intrinsic.CategoricalEquations.ofTerm false t

/-- Reflection and preservation hold at either effect. -/
theorem related_iff {a b : SSA.Tm S ε Γ A} :
    AbortEquiv false .nil (context Γ) (toIter a) (toIter b) (typeCode A) ↔
      (sourceSetoid ε Γ A).r a b := by
  cases ε with
  | pure => exact toIter_pEqv_iff
  | imp => exact toIter_eqv_iff

/-- The forward map needs no choice of typing or representative. -/
def encodeClass : SourceClass ε Γ A → NativeClass ε Γ A :=
  Quotient.map encode (fun _ _ h => related_iff.mpr h)

end Silmaril.Calculi.SSABridge.Reflection
