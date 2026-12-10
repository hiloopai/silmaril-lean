module

public import Silmaril.Logic.Lem.Indreln.Defs

/-! # Witness constructors and checkers for conjunctive Lem rules

Each rule contributes a constructor carrying the quantified values in source
order and one child of the appropriate witness type per relation premise.
Guards and argument equality are checked when consuming the witness.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}

def conjunctive : Premise F σ Γ → Bool
  | .test _ | .call _ => true
  | .both p q => conjunctive p && conjunctive q
  | .either _ _ => false

def calls : Premise F σ Γ → List (Atom F σ Γ)
  | .test _ | .either _ _ => []
  | .call a => [a]
  | .both p q => calls p ++ calls q

variable {T : TypeModel} (M : Model F) (δ : TyEnv n)

def guards (ρ : Env δ Γ) : Premise F σ Γ → Bool
  | .test t => t.eval M δ ρ
  | .call _ => true
  | .both p q => guards ρ p && guards ρ q
  | .either _ _ => false

abbrev Slot (B : Block F σ) := Fin B.rules.length
abbrev clause (B : Block F σ) (k : Slot B) := B.rules.get k
abbrev Child (r : Rule F σ) := Fin (calls r.premise).length
abbrev child (r : Rule F σ) (j : Child r) := (calls r.premise).get j

def constructorName (r : Rule F σ) : String := r.name ++ "_witness"

variable (T) (B : Block F σ)

/-- Explicit indices allow mutual witness types with different argument telescopes. -/
inductive Witness : Fin m → Type where
  | node (k : Slot B) (ρ : Env δ (clause B k).locals.types)
      (sub : ∀ j, Witness (child (clause B k) j).rel) : Witness (clause B k).head.rel

variable {T B δ}

abbrev EqualArgs (T : TypeModel) (σ : Signature n m) (δ : TyEnv n) :=
  ∀ i, DecidableEq (Args T σ δ i)

def agrees {i : Fin m} (eqs : EqualArgs T σ δ) (got : Option (Args T σ δ i)) (xs : Args T σ δ i) : Bool :=
  letI := eqs i
  decide (got = some xs)

/-- A malformed child can have the right relation but the wrong arguments.
The checker compares the complete returned tuple. -/
def check (eqs : EqualArgs T σ δ) : {i : Fin m} →
    Witness T δ B i → Option (Args T σ δ i)
  | _, .node k ρ sub =>
    let r := clause B k
    if guards M δ ρ r.premise = true ∧
        ∀ j : Fin (calls r.premise).length, agrees eqs (check eqs (sub j)) ((child r j).fact M δ ρ).2 = true
    then some (r.head.fact M δ ρ).2 else none

end Silmaril.Logic.Lem.Indreln.Generation
