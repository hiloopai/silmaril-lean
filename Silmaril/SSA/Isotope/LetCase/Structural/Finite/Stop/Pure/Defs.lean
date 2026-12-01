module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs

/-! # Repaired LetCase with declared-pure primitives

The purity test `pe` is arbitrary. `ValidAt pe` is the existing repaired
LetIter validity of the embedded derivations at that purity test: its models
interpret every declared-pure primitive by a value morphism.

`erase` replaces each call of a declared-pure primitive by its argument
followed by `()`. When every declared-pure primitive returns unit
(`PureUnit`), erasure is a native equation. `pureModel` interprets such
primitives purely, by `()`, and is the pending-request model on all others,
so a pure call is never logged as a request.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Every declared-pure primitive returns unit. Argument types are arbitrary. -/
def PureUnit (pe : ε) : Prop := ∀ f : Φ, IsPure pe f → instrTrg (τ := Ty α) f = .unit

/-- Repaired validity at purity test `pe`, for the embedded derivations. -/
def ValidAt (pe : ε) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) : Prop :=
  LetIter.Semantics.Categorical.Syntactic.RepairedLocallySmallValidity pe
    (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

/-- No declared-pure primitive occurs. -/
def NoPure (pe : ε) : {n : Nat} → Tm Empty Φ n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => ¬ IsPure pe f ∧ NoPure pe a
  | _, .let₁ a b => NoPure pe a ∧ NoPure pe b
  | _, .pair a b => NoPure pe a ∧ NoPure pe b
  | _, .let₂ a b => NoPure pe a ∧ NoPure pe b
  | _, .inl a => NoPure pe a
  | _, .inr a => NoPure pe a
  | _, .case e l r => NoPure pe e ∧ NoPure pe l ∧ NoPure pe r
  | _, .abort a => NoPure pe a

open Classical in
/-- Replace each declared-pure call by its argument followed by `()`. -/
noncomputable def erase (pe : ε) : {n : Nat} → Tm Empty Φ n → Tm Empty Φ n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .unit => .unit
  | _, .op f a => if IsPure pe f then .let₁ (erase pe a) .unit else .op f (erase pe a)
  | _, .let₁ a b => .let₁ (erase pe a) (erase pe b)
  | _, .pair a b => .pair (erase pe a) (erase pe b)
  | _, .let₂ a b => .let₂ (erase pe a) (erase pe b)
  | _, .inl a => .inl (erase pe a)
  | _, .inr a => .inr (erase pe a)
  | _, .case e l r => .case (erase pe e) (erase pe l) (erase pe r)
  | _, .abort a => .abort (erase pe a)

open Classical in
/-- Declared-pure unit-returning primitives return `()` without being logged;
every other primitive is a pending-request call. -/
noncomputable def pureModel (pe : ε) : Isotope.Semantics.InstructionModel (Val α) Φ (Obs α Φ) where
  eval f x := if h : IsPure pe f ∧ instrTrg (τ := Ty α) f = .unit then
      pure (cast (congrArg (Val α) h.2.symm) PUnit.unit)
    else (pendingModel (Φ := Φ)).eval f x

/-- Run an exact derivation in `pureModel`. -/
noncomputable def prunP (pe : ε) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n}
    {A : Ty α} (d : Derivation Φ Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (Val α) β) :
    Obs α Φ (Val α A) :=
  d.denote (Val α) (pureModel pe) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure
