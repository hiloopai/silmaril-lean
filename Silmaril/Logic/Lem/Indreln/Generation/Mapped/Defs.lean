module

public import Silmaril.Logic.Lem.Indreln.Generation.Thms

/-! # Positive premises over finite lists

An assignment can require a variable number of further facts. In Lem's
generated witness layout these facts have no fields. A certificate
supplies the missing subtrees, preserving all ordinary child fields.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Generation.Mapped

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m}
  (T : TypeModel) (δ : TyEnv n) (B : Block F σ)

abbrev Demands := (k : Slot B) → Env δ (clause B k).locals.types → List (Fact T σ δ)

variable {T δ B} (M : Model F) (D : Demands T δ B)

/-- Ordinary conditions and direct calls retain their interpretation.
Every fact required by a list premise must hold in the *same* family. -/
def Closed (X : Relations T σ δ) : Prop :=
  ∀ k ρ, (clause B k).premise.holds M δ X ρ → (∀ f ∈ D k ρ, f.holds X) →
    ((clause B k).head.fact M δ ρ).holds X

def denotes : Relations T σ δ := fun i => {xs | ∀ X, Closed M D X → xs ∈ X i}

inductive Certificate : Fin m → Type where
  | node (k : Slot B) (ρ : Env δ (clause B k).locals.types)
      (direct : ∀ j, Certificate (child (clause B k) j).rel)
      (mapped : ∀ j : Fin (D k ρ).length, Certificate ((D k ρ).get j).1) :
      Certificate (clause B k).head.rel

def forget : {i : Fin m} → Certificate D i → Witness T δ B i
  | _, .node k ρ sub _ => .node k ρ (fun j => forget (sub j))

variable (eqs : EqualArgs T σ δ)

/-- Check complete finite evidence, with no relation oracle. -/
def verify : {i : Fin m} → Certificate D i → Option (Args T σ δ i)
  | _, .node k ρ sub more =>
    let r := clause B k
    if guards M δ ρ r.premise = true ∧
        (∀ j : Child r, agrees eqs (verify (sub j)) ((child r j).fact M δ ρ).2 = true) ∧
        (∀ j : Fin (D k ρ).length, agrees eqs (verify (more j)) ((D k ρ).get j).2 = true)
    then some (r.head.fact M δ ρ).2 else none

/-- Check just the original fields. The caller must supply tests for the
mapped facts. A missing test cannot be interpreted as non-derivability. -/
def check (test : Fact T σ δ → Bool) : {i : Fin m} → Witness T δ B i → Option (Args T σ δ i)
  | _, .node k ρ sub =>
    let r := clause B k
    if guards M δ ρ r.premise = true ∧
        (∀ j : Child r, agrees eqs (check test (sub j)) ((child r j).fact M δ ρ).2 = true) ∧
        (D k ρ).all test = true
    then some (r.head.fact M δ ρ).2 else none

end Silmaril.Logic.Lem.Indreln.Generation.Mapped
