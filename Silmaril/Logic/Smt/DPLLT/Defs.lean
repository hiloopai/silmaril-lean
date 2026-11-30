module

public import Silmaril.Logic.SAT.Institution.Defs
public import Silmaril.Logic.Smt.Uflia.Defs

/-! # SAT abstraction for clausal ground SMT

The input gives a finite table of ground Boolean terms and a CNF over its
indices. Each term is interpreted as a whole by the existing UFLIA model.
Boolean structure above those terms is already clausal. The abstraction
uses DIMACS variables `i + 1` for table indices `i`.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT

variable {U : Type} {A : Uflia.Signature U}

/-- A finite table of theory atoms in one signature. Different entries may name the same term. -/
structure AtomMap (A : Uflia.Signature U) where
  formulas : Array (Uflia.Formula A)

abbrev AtomMap.Index (atoms : AtomMap A) := Fin atoms.formulas.size

abbrev Literal (atoms : AtomMap A) := SAT.Institution.Literal atoms.Index
abbrev Clause (atoms : AtomMap A) := SAT.Institution.Clause atoms.Index
abbrev Problem (atoms : AtomMap A) := SAT.Institution.Problem atoms.Index
abbrev TheoryLiteral (A : Uflia.Signature U) := SAT.Institution.Literal (Uflia.Formula A)
abbrev Assignment := SAT.Assignment

variable (atoms : AtomMap A)

def abstractLiteral (l : Literal atoms) : SAT.Lit :=
  if l.positive then Int.ofNat (l.atom.val + 1) else Int.negSucc l.atom.val

def abstractClause (C : Clause atoms) : SAT.Clause := C.map (abstractLiteral atoms)

def abstract (F : Problem atoms) : SAT.CNF := F.map (abstractClause atoms)

def liftLiteral (l : Literal atoms) : TheoryLiteral A :=
  l.rename (fun i => atoms.formulas[i])

def TheoryLiteral.toFormula (l : TheoryLiteral A) : Uflia.Formula A :=
  if l.positive then l.atom else .app .not (fun _ => l.atom)

/-- Recompose a clause as a ground UFLIA disjunction, with false for the empty clause. -/
def recomposeClause : Clause atoms → Uflia.Formula A
  | [] => Uflia.Term.boolean false
  | l :: C => .app .or (Fin.cases (liftLiteral atoms l).toFormula (fun _ => recomposeClause C))

def recompose (F : Problem atoms) : Uflia.Problem A := F.map (recomposeClause atoms)

/-- Project a model onto the atom variables. Unused variables have the default value false. -/
noncomputable def project (M : Uflia.Model A) : Assignment
  | 0 => false
  | i + 1 => if h : i < atoms.formulas.size then M.eval atoms.formulas[i] else false

/-- Agreement concerns exactly the atom variables of this table. -/
def Realizes (M : Uflia.Model A) (τ : Assignment) : Prop :=
  ∀ i : atoms.Index, M.eval atoms.formulas[i] = τ (i.val + 1)

def Realizable (τ : Assignment) : Prop := ∃ M, Realizes atoms M τ

/-- A partial assignment given by a conjunction of signed atom assumptions. -/
abbrev Trail := List (Literal atoms)

variable {atoms}

def Trail.Agrees (σ : Trail atoms) (τ : Assignment) : Prop :=
  ∀ l ∈ σ, (abstractLiteral atoms l).eval τ = true

def Trail.Holds (σ : Trail atoms) (M : Uflia.Model A) : Prop :=
  ∀ l ∈ σ, M.Holds (liftLiteral atoms l).toFormula

/-- Translate each signed assumption in trail order. Negative literals use built-in `not`. -/
def Trail.toUflia (σ : Trail atoms) : Uflia.Problem A :=
  σ.map fun l => (liftLiteral atoms l).toFormula

/-- The negation of the conjunction of assumptions, as one clause. -/
def Trail.blockingClause (σ : Trail atoms) : Clause atoms :=
  σ.map fun l => ⟨l.atom, !l.positive⟩

variable (atoms)

/-- A theory-valid clause may be appended to any problem over the same atom map. -/
def ValidClause (C : Clause atoms) : Prop :=
  ∀ M : Uflia.Model A, M.Holds (recomposeClause atoms C)

end Silmaril.Logic.Smt.DPLLT
