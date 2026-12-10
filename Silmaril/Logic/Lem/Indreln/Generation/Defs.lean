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

/-- A witness records only the head member, the locals and the ordered
child members of each clause. Guard and head expressions belong to the rules. -/
structure Constructor (n m : Nat) where
  head : Fin m
  locals : Telescope n
  count : Nat
  child : Fin count → Fin m

structure Shape (n m : Nat) where
  count : Nat
  ctor : Fin count → Constructor n m

abbrev shape : Shape n m :=
  ⟨B.rules.length, fun k =>
    let r := clause B k
    ⟨r.head.rel, r.locals, (calls r.premise).length, fun j => (child r j).rel⟩⟩

/-- The witness carrier depends on the shape and the field carriers
alone. Semantic checks, including child argument equality, are separate. -/
inductive Tree (s : Shape n m) (fields : Fin s.count → Type) : Fin m → Type where
  | node (k : Fin s.count) (ρ : fields k)
      (sub : ∀ j, Tree s fields ((s.ctor k).child j)) : Tree s fields (s.ctor k).head

abbrev Shape.value (s : Shape n m) := Tree s (fun k => @Env n _ T δ (s.ctor k).locals.types)

abbrev Witness := (shape B).value T δ

variable {T B δ}

@[match_pattern] abbrev Witness.node (k : Slot B) (ρ : @Env _ _ T δ (clause B k).locals.types)
    (sub : ∀ j, Witness T δ B (child (clause B k) j).rel) : Witness T δ B (clause B k).head.rel :=
  Tree.node (s := shape B) (fields := fun j => Env δ (clause B j).locals.types) k ρ sub

/-- A derivation records one instance of a conjunctive rule. The
premise at the full relation checks its ordinary tests. Each relation
occurrence must then have its own derivation at the required arguments. -/
def Valid : {i : Fin m} → Witness T δ B i → Args T σ δ i → Prop
  | _, .node k ρ sub, xs =>
    let r := clause B k
    (conjunctive r.premise = true ∧ r.premise.holds M δ (fun _ => Set.univ) ρ) ∧
      (∀ j, Valid (sub j) ((child r j).fact M δ ρ).2) ∧ (r.head.fact M δ ρ).2 = xs

def conclusion : {i : Fin m} → Witness T δ B i → Args T σ δ i
  | _, .node k ρ _ => ((clause B k).head.fact M δ ρ).2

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
