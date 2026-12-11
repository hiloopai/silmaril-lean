module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms

/-! # One inductive declaration with earlier, fixed predicates

A shape allocates types only. A site enables just its own rows. An
input has a predicate and a checker on the *same* indexed carrier used
by its constructors. There is no traversal of an input's rules here.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core Generation

variable {m : Nat} (T : TypeModel) (σ : Signature 0 m) (S : Shape 0 m)

structure Input (i : Fin m) where
  pred : Args T σ Fin.elim0 i → Bool
  read : S.value T Fin.elim0 i → Option (Args T σ Fin.elim0 i)

/-- Instantiation of one typed clause. Only the direct premises have
witness fields. The mapped premises are facts in the same family. -/
structure Step (c : Constructor 0 m) where
  guards : Bool
  direct : ∀ j, Args T σ Fin.elim0 (c.child j)
  mapped : List (Fact T σ Fin.elim0)
  head : Args T σ Fin.elim0 c.head

abbrev Row (c : Constructor 0 m) := @Env 0 _ T Fin.elim0 c.locals.types → Step T σ c

structure Site where
  input : ∀ i, Option (Input T σ S i)
  row : ∀ k, Option (Row T σ (S.ctor k))

variable {T σ S}

def Step.holds {c : Constructor 0 m} (z : Step T σ c) (X : Relations T σ Fin.elim0) : Prop :=
  z.guards = true ∧ (∀ j, z.direct j ∈ X (c.child j)) ∧ ∀ f ∈ z.mapped, f.holds X

namespace Site
variable (b : Site T σ S)

def Closed (X : Relations T σ Fin.elim0) : Prop :=
  (∀ i a, b.input i = some a → ∀ xs, a.pred xs = true → xs ∈ X i) ∧
  ∀ k r, b.row k = some r → b.input (S.ctor k).head = none →
    ∀ ρ, (r ρ).holds X → (r ρ).head ∈ X (S.ctor k).head

def denotes : Relations T σ Fin.elim0 := fun i => {xs | ∀ X, b.Closed X → xs ∈ X i}

/-- Full quantification asks whether there is a closed family excluding
this fact. The option supplies a point even if there is no such family. -/
def accepts (Q : Adapter.Full T) (f : Fact T σ Fin.elim0) : Bool :=
  Q.val _ .all (fun _ => ⟨Option {X // b.Closed X ∧ ¬ f.holds X}, none⟩) Option.isNone

def ExactInputs : Prop :=
  ∀ i a, b.input i = some a → ∀ xs, (∃ v, a.read v = some xs) ↔ a.pred xs = true

variable (eqs : EqualArgs T σ Fin.elim0) (test : Fact T σ Fin.elim0 → Bool)

/-- At a boundary, pass the entire subtree to the original checker.
At a local constructor, compare every returned tuple in field order. -/
def read : {i : Fin m} → S.value T Fin.elim0 i → Option (Args T σ Fin.elim0 i)
  | _, .node k ρ sub =>
    match b.input (S.ctor k).head with
    | some a => a.read (.node k ρ sub)
    | none =>
      match b.row k with
      | none => none
      | some r =>
        let z := r ρ
        if z.guards = true ∧ (∀ j, agrees eqs (read (sub j)) (z.direct j) = true) ∧
            z.mapped.all test = true then some z.head else none

end Site
end Silmaril.Logic.Lem.Indreln.Source.Separate
