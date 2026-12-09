module

public import Silmaril.Logic.Smt.FiniteGuarded.Defs
public import Init.Data.List.Nat.Range

@[expose] public section

namespace Silmaril.Logic.Smt.FiniteGuarded.Staged

/-- The stage number, row and column. Stage zero materializes the input. -/
abbrev Key (n : Nat) := Nat × Fin n × Fin n
abbrev Names (n : Nat) := Key n → String

/-- A convenient naming policy; packing and caller freshness are checked
on the actual names, not inferred from this prefix. -/
def indexedNames (prefixName : String) {n : Nat} : Names n :=
  fun (j, a, b) => s!"{prefixName}_{j}_{a.val}_{b.val}"

def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)

def keys (n count : Nat) : List (Key n) :=
  (List.range (count + 1)).flatMap fun j => (pairs n).map (j, ·)

def declarations {n : Nat} (names : Names n) (count : Nat) : List (String × Ty) :=
  (keys n count).map fun q => (names q, .bool)

/-- Check names in the combined context, including collisions of different
sorts, collisions between stages, and duplicates in the old context. -/
def Fresh {n : Nat} (Γ : List (String × Ty)) (names : Names n) (count : Nat) : Prop :=
  ((Γ ++ declarations names count).map Prod.fst).Nodup

instance {n : Nat} (Γ : List (String × Ty)) (names : Names n) (count : Nat) :
    Decidable (Fresh Γ names count) := inferInstanceAs (Decidable (List.Nodup _))

def cells {n : Nat} (names : Names n) (j : Nat) : TermMatrix n :=
  fun a b => .var (names (j, a, b))

def eqTerm (l r : Term) : Term := .app .eq (.cons l (.cons r .nil))

def equations {n : Nat} (lhs rhs : TermMatrix n) : List Term :=
  (pairs n).map fun (a, b) => eqTerm (lhs a b) (rhs a b)

/-- Exactly one materialization of each input cell and one equation per
pivot and cell. A pivot RHS uses three variable references to the preceding
stage, never the preceding equations or `warshallTerms`. -/
def assertions {n : Nat} (names : Names n) (ks : List (Fin n)) (input : TermMatrix n) : List Term :=
  equations (cells names 0) input ++ ks.zipIdx.flatMap fun (k, j) =>
    equations (cells names (j + 1)) (throughTerms (cells names j) k)

structure Block (Γ : List (String × Ty)) {n : Nat} (ks : List (Fin n)) (input : TermMatrix n) where
  names : Names n
  fresh : Fresh Γ names ks.length

def compile (Γ : List (String × Ty)) {n : Nat} (ks : List (Fin n)) (input : TermMatrix n) (names : Names n) :
    Option (Block Γ ks input) :=
  if h : Fresh Γ names ks.length then some ⟨names, h⟩ else none

/-- The pivot order is exactly the order of the existing expanded encoder. -/
def warshall (Γ : List (String × Ty)) {n : Nat} (input : TermMatrix n) (names : Names n) :
    Option (Block Γ (List.finRange n).reverse input) := compile Γ _ input names

variable {Γ : List (String × Ty)} {n : Nat} {ks : List (Fin n)} {input : TermMatrix n}

def Block.decls (b : Block Γ ks input) : List (String × Ty) := Γ ++ declarations b.names ks.length

def Block.asserts (b : Block Γ ks input) : List Term := assertions b.names ks input

def Block.output (b : Block Γ ks input) : TermMatrix n := cells b.names ks.length

def Sorted (Γ : List (String × Ty)) (ρ : Model) : Prop :=
  ∀ d ∈ Γ, (ρ d.1).hasSort d.2 = true

def Agrees (Γ : List (String × Ty)) (ρ : Model) (τ : Model) : Prop :=
  ∀ d ∈ Γ, τ d.1 = ρ d.1

def Evaluates (Γ : List (String × Ty)) (ρ : Model) {n : Nat} (r : TermMatrix n) (v : BoolMatrix n) : Prop :=
  ∀ a b, (r a b).eval Γ ρ = some (.bool (v a b))

def Block.Holds (b : Block Γ ks input) (ρ : Model) : Prop :=
  Sorted b.decls ρ ∧ ∀ t ∈ b.asserts, t.eval b.decls ρ = some (.bool true)

/-- Values assigned to stage variables by a canonical extension. This Boolean
calculation is independent of SMT names and of whether the input was guarded. -/
def stageValue {n : Nat} (ks : List (Fin n)) (v : BoolMatrix n) : Key n → Bool :=
  fun (j, a, b) => boolStages (ks.take j) v a b

def valuation {n : Nat} (names : Names n) (ks : List (Fin n)) (v : BoolMatrix n) : List (String × Bool) :=
  (keys n ks.length).map fun q => (names q, stageValue ks v q)

/-- Leave old declarations untouched and assign each fresh cell its bounded
prefix closure. Names outside the extended context are irrelevant. -/
def Block.extend (b : Block Γ ks input) (ρ : Model) (v : BoolMatrix n) : Model := fun x =>
  match (valuation b.names ks v).lookup x with
  | some w => .bool w
  | none => ρ x

end Silmaril.Logic.Smt.FiniteGuarded.Staged
