module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.Defs

/-! # A repeated lookup after a lookup on the payload

This reuses `AdaptiveAlias.Example`: `find : atom → atom + unit` is declared
pure, over one input atom `x`. Every program is `case find(x) of inl a ⇒ … | inr u ⇒ …`.

- `twoLookups` binds `find(a)` and then `find(x)` again, and returns both
  answers. The second is an exact repeat of the prefix key.
- `oneLookup` binds only `find(a)` and returns its answer with `inl a`.
- `sameTwice` binds the same two queries but returns `find(a)`'s answer
  twice.
- `repeatRight` repeats `find(x)` in the right branch and returns it;
  `injectRight` returns `inr u` instead.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open AdaptiveAlias.Example

abbrev pairTy : Ty Unit := .product ansTy ansTy

/-- `find(a)` and then `find(x)` in the left branch: `a` is slot `0`, `x`
slot `1`. -/
def findBoth : Fin 2 → Query FindOp (oneAtom.snoc (.base ())) :=
  Fin.cases ⟨.find, .var 0 () rfl⟩ (fun _ => ⟨.find, .var 1 () rfl⟩)

abbrev bothCtx : BoundCtx (Ty Unit) 4 := ((oneAtom.snoc (.base ())).snoc ansTy).snoc ansTy

/-- Return `find(a)`'s answer and the repeat's answer. -/
def returnBoth : Tm Empty FindOp 4 := .pair (.bv 1) (.bv 0)

/-- Return `find(a)`'s answer twice. -/
def returnFirstTwice : Tm Empty FindOp 4 := .pair (.bv 1) (.bv 1)

/-- Return `find(a)`'s answer with `inl a`. -/
def returnWithPayload : Tm Empty FindOp 3 := .pair (.bv 0) (.inl (.bv 1))

/-- In the right branch, return `inr u` twice. -/
def rightPair : Tm Empty FindOp 2 := .pair (.inr (.bv 0)) (.inr (.bv 0))

def returnBothDerivation : Derivation FindOp Γ₀ bothCtx returnBoth pairTy :=
  .pair (varDerivation 1 rfl) (varDerivation 0 rfl)

def returnFirstTwiceDerivation : Derivation FindOp Γ₀ bothCtx returnFirstTwice pairTy :=
  .pair (varDerivation 1 rfl) (varDerivation 1 rfl)

def returnWithPayloadDerivation :
    Derivation FindOp Γ₀ leftCtx returnWithPayload pairTy :=
  .pair (varDerivation 0 rfl) (.inl (varDerivation 1 rfl))

def rightPairDerivation : Derivation FindOp Γ₀ (oneAtom.snoc .unit) rightPair pairTy :=
  .pair (.inr (varDerivation 0 rfl)) (.inr (varDerivation 0 rfl))

def noRight : Fin 0 → Query FindOp (oneAtom.snoc .unit) := Fin.elim0

/-- `find(x)` repeated in the right branch: `x` is slot `1`. -/
def findRight : Fin 1 → Query FindOp (oneAtom.snoc .unit) := fun _ => ⟨.find, .var 1 () rfl⟩

def noLeft : Fin 0 → Query FindOp (oneAtom.snoc (.base ())) := Fin.elim0

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example
