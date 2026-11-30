module

public import Silmaril.Logic.Smt.DPLLT.Defs
public import Silmaril.Logic.Smt.Uflia.Thms
public import Silmaril.Logic.Inst.Satisfiability.Defs

/-! # A proof-producing DPLL(T) calculus

A node carries its current clauses and signed trail. A decision tries one
polarity. If it refutes that branch, chronological backtracking discards its
trail extensions and learned clauses and tries the opposite polarity at the
same decision. A refutation needs both branches closed. A successful branch
can return its model immediately.

The rules check local premises. A theory oracle can supply a kernel-checked
institution certificate or return `none`. Its negative answer can close a
branch, justify propagation by refuting the opposite literal, or license a
blocking clause. A model leaf checks the Boolean CNF and trail against an
assignment realized by the supplied SMT model.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}

def opposite (l : Literal atoms) : Literal atoms := ⟨l.atom, !l.positive⟩

def sameLiteral (l k : Literal atoms) : Bool :=
  l.atom == k.atom && l.positive == k.positive

def contains (σ : Trail atoms) (l : Literal atoms) : Bool := σ.any (sameLiteral l)

/-- An atom is fresh when neither polarity occurs on the trail. -/
def Fresh (σ : Trail atoms) (i : atoms.Index) : Prop :=
  (σ.any fun l => l.atom == i) = false

instance (σ : Trail atoms) (i : atoms.Index) : Decidable (Fresh σ i) :=
  inferInstanceAs (Decidable (_ = false))

/-- A trail covers the entire finite atom table, possibly including unused atoms. -/
def Total (σ : Trail atoms) : Prop := ∀ i : atoms.Index, ¬ Fresh σ i

/-- Each literal in the clause is opposed by an assumption on the trail. -/
def Falsifies (σ : Trail atoms) (C : Clause atoms) : Prop :=
  (C.all fun l => contains σ (opposite l)) = true

instance (σ : Trail atoms) (C : Clause atoms) : Decidable (Falsifies σ C) :=
  inferInstanceAs (Decidable (_ = true))

/-- The clause contains the fresh literal, and the trail opposes every other
literal. Repeated copies of the unit literal are allowed. -/
def IsUnit (σ : Trail atoms) (C : Clause atoms) (l : Literal atoms) : Prop :=
  Fresh σ l.atom ∧ C.any (sameLiteral l) = true ∧
    (C.all fun k => sameLiteral l k || contains σ (opposite k)) = true

instance (σ : Trail atoms) (C : Clause atoms) (l : Literal atoms) :
    Decidable (IsUnit σ C l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The signed trail as a set of sentences of the abstract UFLIA institution. -/
def trailTheory (σ : Trail atoms) : Set (Uflia.room A).Sen :=
  {φ | φ ∈ σ.map (fun l => (liftLiteral atoms l).toFormula)}

/-- The oracle supplies evidence about the trail alone. It may return no answer. -/
abbrev TheoryOracle (atoms : AtomMap A) :=
  (σ : Trail atoms) → Option ((Uflia.room A).Certificate (trailTheory σ))

/-- Only an UNSAT certificate for this exact trail licenses a theory conflict. -/
def TheoryOracle.Refutes (oracle : TheoryOracle atoms) (σ : Trail atoms) : Prop :=
  ∃ h, oracle σ = some (.unsat h)

/-- Declarative completeness only needs oracle answers at total trails. -/
def TheoryOracle.Complete (oracle : TheoryOracle atoms) : Prop :=
  ∀ σ : Trail atoms, Total σ → (oracle σ).isSome = true

inductive Outcome (A : Uflia.Signature U) where
  | unsat
  | sat (model : Uflia.Model A)

/-- A refutation rules out models satisfying both the clauses and trail.
A SAT outcome certifies the particular returned model. -/
def Outcome.Holds (F : Problem atoms) (σ : Trail atoms) : Outcome A → Prop
  | .unsat => ∀ M : Uflia.Model A, σ.Holds M → ¬ (recompose atoms F).Holds M
  | .sat M => σ.Holds M ∧ (recompose atoms F).Holds M

inductive Derivation (oracle : TheoryOracle atoms) :
    Problem atoms → Trail atoms → Outcome A → Prop where
  | clauseConflict {F σ C} (member : C ∈ F) (falsified : Falsifies σ C) :
      Derivation oracle F σ .unsat
  | theoryConflict {F σ core} (support : core ⊆ σ) (conflict : oracle.Refutes core) :
      Derivation oracle F σ .unsat
  | unit {F σ C l result} (member : C ∈ F) (unit : IsUnit σ C l)
      (next : Derivation oracle F (l :: σ) result) : Derivation oracle F σ result
  | theoryPropagate {F σ core l result} (fresh : Fresh σ l.atom) (support : core ⊆ σ)
      (conflict : oracle.Refutes (opposite l :: core))
      (next : Derivation oracle F (l :: σ) result) : Derivation oracle F σ result
  | learn {F σ C result} (valid : ValidClause atoms C)
      (next : Derivation oracle (C :: F) σ result) : Derivation oracle F σ result
  | decideSat {F σ l M} (fresh : Fresh σ l.atom)
      (first : Derivation oracle F (l :: σ) (.sat M)) : Derivation oracle F σ (.sat M)
  | backtrack {F σ l result} (fresh : Fresh σ l.atom)
      (first : Derivation oracle F (l :: σ) .unsat)
      (second : Derivation oracle F (opposite l :: σ) result) : Derivation oracle F σ result
  | model {F σ M} (τ : Assignment) (realizes : Realizes atoms M τ) (agrees : σ.Agrees τ)
      (satisfies : (abstract atoms F).eval τ = true) : Derivation oracle F σ (.sat M)

/-- A solver can package a result with its derivation, and signal an unknown
outcome with `none : Option (CheckedResult oracle F σ)`. -/
abbrev CheckedResult (oracle : TheoryOracle atoms) (F : Problem atoms) (σ : Trail atoms) :=
  { result : Outcome A // Derivation oracle F σ result }

end Silmaril.Logic.Smt.DPLLT.Calculus
