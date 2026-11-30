module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Defs
public import Silmaril.Calculi.TypedLambda.Syntax

/-! # Finite search for simple types of binary lambda terms -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC

open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty)

/-- The minimum context length needed to scope every free index. -/
def contextSize : Term → Nat
  | .var i => i + 1
  | .lam body => contextSize body - 1
  | .app fn arg => max (contextSize fn) (contextSize arg)

/-- Each abstraction or application demands one arrow type in a typing derivation. -/
def arrowCount : Term → Nat
  | .var _ => 0
  | .lam body => arrowCount body + 1
  | .app fn arg => arrowCount fn + arrowCount arg + 1

/-- The maximum number of arrows on a path from the root to an atomic type. -/
def typeDepth {Base : Type} : Ty Base → Nat
  | .base _ => 0
  | .arrow A B => max (typeDepth A) (typeDepth B) + 1

/-- All types up to a given depth over a single atomic type. -/
def typeChoices : Nat → List (Ty Unit)
  | 0 => [.base ()]
  | depth + 1 =>
      let smaller := typeChoices depth
      .base () :: smaller.flatMap fun A => smaller.map (Ty.arrow A)

/-- Search for a type accepted by `accept`, using `choices` for lambda binder types.
The continuation lets the search stop at the first accepted derivation. -/
def searchTypes (choices : List (Ty Unit)) (Γ : List (Ty Unit)) :
    Term → (Ty Unit → Bool) → Bool
  | .var i, accept => (Γ[i]?).any accept
  | .lam body, accept =>
      choices.any fun A => searchTypes choices (A :: Γ) body fun B => accept (.arrow A B)
  | .app fn arg, accept =>
      searchTypes choices Γ fn fun
        | .base _ => false
        | .arrow A B => accept B && searchTypes choices Γ arg (fun T => decide (T = A))
termination_by structural term _ => term

/-- Search for a context of the given length with all its entries in `choices`. -/
def searchContexts (choices : List (Ty Unit)) : Nat → (List (Ty Unit) → Bool) → Bool
  | 0, accept => accept []
  | length + 1, accept =>
      choices.any fun A => searchContexts choices length fun Γ => accept (A :: Γ)

/-- Exhaustive simple typability test for a term, including terms with free indices. -/
def isTypable (term : Term) : Bool :=
  let choices := typeChoices (arrowCount term)
  searchContexts choices (contextSize term) fun Γ => searchTypes choices Γ term fun _ => true

/-- Exhaustive simple typability test in the empty context. -/
def isClosedTypable (term : Term) : Bool :=
  contextSize term == 0 && searchTypes (typeChoices (arrowCount term)) [] term (fun _ => true)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC
