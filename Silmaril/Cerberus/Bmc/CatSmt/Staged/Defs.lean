module

public import Silmaril.Cerberus.Bmc.CatSmt.Defs
public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CatSmt.Staged

open Cat Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix baseTerms and or)
open FiniteGuarded.Staged (Block Names Sorted)

/-- Accumulated definitions, not ordinary check predicates. Keeping these
separate lets a model have false checks without failing to define the cells. -/
structure Context where
  decls : List (String × Ty)
  definitions : List Term

def Context.start (Γ : List (String × Ty)) : Context := ⟨Γ, []⟩

def Context.push (c : Context) {n : Nat} {ks : List (Fin n)} {r : TermMatrix n} (b : Block c.decls ks r) : Context :=
  ⟨b.decls, c.definitions ++ b.asserts⟩

/-- Local Boolean evaluability, independent of the truth of the equations. -/
def Context.Defined (c : Context) (ρ : Model) : Prop :=
  ∀ t ∈ c.definitions, ∃ v : Bool, t.eval c.decls ρ = some (.bool v)

def Context.Holds (c : Context) (ρ : Model) : Prop :=
  Sorted c.decls ρ ∧ ∀ t ∈ c.definitions, t.eval c.decls ρ = some (.bool true)

/-- A zero-pivot block materializes a prepared simple binding. For `+` and
`*`, stage zero is the guarded relation, not an expanded closure. -/
def bindingInput {n : Nat} {α : Type} (ι : Inputs n) (ref : α → TermMatrix n) : Expr α → TermMatrix n
  | .simple s => bindingTerms ι ref (.simple s)
  | .plus s | .star s => baseTerms ι.active (simpleTerms ι ref s)

def bindingPivots {n : Nat} {α : Type} : Expr α → List (Fin n)
  | .simple _ => []
  | .plus _ | .star _ => (List.finRange n).reverse

/-- Boolean input snapshot for the canonical model extension. -/
def bindingValue {n : Nat} {α : Type} (η : Env n) (ref : α → Matrix n) : Expr α → Matrix n
  | .simple s => (Expr.simple s).evalBinding η ref
  | .plus s | .star s => (s.eval η ref).guard η.active

abbrev BindingBlock {n : Nat} {α : Type} (c : Context) (ι : Inputs n) (ref : α → TermMatrix n) (e : Expr α) :=
  Block c.decls (bindingPivots e) (bindingInput ι ref e)

def compileBinding {n : Nat} {α : Type} (c : Context) (ι : Inputs n) (ref : α → TermMatrix n) (e : Expr α)
    (names : Names n) : Option (BindingBlock c ι ref e) :=
  FiniteGuarded.Staged.compile c.decls (bindingPivots e) (bindingInput ι ref e) names

/-- The star diagonal is restricted to active vertices and is not seeded into
positive closure. References use the output cells, not their defining terms. -/
def bindingOutput {n : Nat} {α : Type} {c : Context} {ι : Inputs n} {ref : α → TermMatrix n} {e : Expr α}
    (b : BindingBlock c ι ref e) : TermMatrix n :=
  match e with
  | .star _ => fun a z => or (and (ι.active a) (diag a z)) (b.output a z)
  | _ => b.output

def checkPivots (n : Nat) : CheckKind → List (Fin n)
  | .acyclic => (List.finRange n).reverse
  | _ => []

def checkInput {n : Nat} {α : Type} (ι : Inputs n) (ref : α → TermMatrix n) (e : SimpleExpr α) : TermMatrix n :=
  baseTerms ι.active (simpleTerms ι ref e)

def checkValue {n : Nat} {α : Type} (η : Env n) (ref : α → Matrix n) (e : SimpleExpr α) : Matrix n :=
  (e.eval η ref).guard η.active

abbrev CheckBlock {n : Nat} {α : Type} (c : Context) (ι : Inputs n) (ref : α → TermMatrix n)
    (k : CheckKind) (e : SimpleExpr α) := Block c.decls (checkPivots n k) (checkInput ι ref e)

def compileCheck {n : Nat} {α : Type} (c : Context) (ι : Inputs n) (ref : α → TermMatrix n) (k : CheckKind)
    (e : SimpleExpr α) (names : Names n) : Option (CheckBlock c ι ref k e) :=
  FiniteGuarded.Staged.compile c.decls (checkPivots n k) (checkInput ι ref e) names

/-- The acyclicity predicate tests the diagonal of the already closed matrix.
It never calls the expanded closure compiler. -/
def checkOutput {n : Nat} {α : Type} {c : Context} {ι : Inputs n} {ref : α → TermMatrix n} {k : CheckKind}
    {e : SimpleExpr α} (b : CheckBlock c ι ref k e) : Term :=
  match k with
  | .empty => checkTerm .empty b.output
  | .irreflexive | .acyclic => checkTerm .irreflexive b.output

/-- Local resolver for a binding before choosing stage names. Constraints can
use the existing `SimpleExpr.resolve` directly. Program traversal is separate. -/
def resolveBinding {α : Type} (bindings : BindingsOf α) (b : Binding) : Except Error (Expr α) := do
  if b.name == .ordinary "__bmc_hb" then throw .reservedName
  if (bindings.lookup b.name).isSome then throw (.duplicateBinding b.name)
  b.body.resolve bindings

end Silmaril.Cerberus.Bmc.CatSmt.Staged
