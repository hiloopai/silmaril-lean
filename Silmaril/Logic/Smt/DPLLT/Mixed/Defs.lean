module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Defs

/-! # Mixed obligations: theory lemmas and a strengthened Boolean skeleton

A source carries a Boolean skeleton over a typed atom table and the clauses proposed to
strengthen it. The clauses use the same table, so an atom keeps the interpretation of its
formula at every use. The emitted obligations are one theory lemma for each proposed clause
and the exact DIMACS CNF of the skeleton with every proposed clause appended.

`Obligation` is a sum. A lemma is valid when it holds in every UFLIA model (`ValidClause`), and
a CNF is valid when it is unsatisfiable. Each side has its own checker and certificate type
(`SoundChecker.sum`); the theory checker is a parameter.

Three front ends provide the skeleton:

* `Clausal`: an atom table and clauses over its indices, read back as the UFLIA problem
  `recompose atoms clauses`. Its CNF is `DPLLT.abstract`, which the kernel can evaluate.
* `Source`: a nonclausal UFLIA problem, clausified by `Clausification.skeleton` (Std's cached
  AIG and Tseitin encoder). That CNF is evaluated by compiled code. The kernel cannot reduce
  it, because the AIG cache hashes its nodes with the opaque `mixHash`.
* `Clausified`: a nonclausal UFLIA problem with a table and CNF that are proved `Faithful` to
  it. The constructors in `Mixed.Thms` take them from `Clausification.Direct.encode`, which the
  kernel evaluates, or from a compiler candidate accepted by `Direct.Candidate.check`.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Mixed

open Clausification (AtomTest skeleton)

variable {U : Type} {A : Uflia.Signature U}

/-- A clause over a particular atom table. -/
abbrev Lemma (A : Uflia.Signature U) := (atoms : AtomMap A) × Clause atoms

/-- The clause holds in every UFLIA model. -/
def Lemma.Valid (q : Lemma A) : Prop := ValidClause q.1 q.2

/-- A theory lemma or a propositional refutation problem. -/
abbrev Obligation (A : Uflia.Signature U) := Lemma A ⊕ SAT.CNF

/-- Each obligation is valid in its own sense. -/
def Obligation.Valid : Obligation A → Prop := Sum.elim Lemma.Valid SAT.CNF.Unsat

/-- The strengthened CNF, then every proposed lemma. -/
def emit {atoms : AtomMap A} (cnf : SAT.CNF) (lemmas : Problem atoms) : List (Obligation A) :=
  .inr cnf :: lemmas.map fun C => .inl ⟨atoms, C⟩

/-! ## Clausal front end -/

/-- Clauses over a typed atom table, with the clauses proposed to strengthen them. -/
structure Clausal (A : Uflia.Signature U) where
  atoms : AtomMap A
  clauses : Problem atoms
  lemmas : Problem atoms

/-- The source judgment: the recomposed UFLIA problem has no model. -/
def Clausal.Unsat (p : Clausal A) : Prop := (recompose p.atoms p.clauses).Unsat

/-- The abstracted clauses followed by the abstracted lemmas. -/
def Clausal.cnf (p : Clausal A) : SAT.CNF := abstract p.atoms p.clauses ++ abstract p.atoms p.lemmas

def Clausal.obligations (p : Clausal A) : List (Obligation A) := emit p.cnf p.lemmas

/-! ## Nonclausal front end -/

/-- A problem and the clauses proposed to strengthen its skeleton. -/
structure Source (A : Uflia.Signature U) (test : Option (AtomTest A) := none) where
  problem : Uflia.Problem A
  lemmas : Problem (skeleton problem test).atoms

variable {test : Option (AtomTest A)}

/-- The source judgment ignores the proposed lemmas. -/
def Source.Unsat (p : Source A test) : Prop := p.problem.Unsat

/-- The skeleton CNF followed by the proposed lemmas in the skeleton's numbering. -/
def Source.cnf (p : Source A test) : SAT.CNF :=
  (skeleton p.problem test).cnf ++ abstract (skeleton p.problem test).atoms p.lemmas

def Source.obligations (p : Source A test) : List (Obligation A) := emit p.cnf p.lemmas

/-! ## Faithful front end -/

/-- A problem, a table and CNF faithful to it, and the clauses proposed to strengthen the CNF.
The `faithful` field is a proof, discharged by the encoder or candidate theorems. -/
structure Clausified (A : Uflia.Signature U) where
  problem : Uflia.Problem A
  atoms : AtomMap A
  cnf : SAT.CNF
  faithful : Clausification.Faithful atoms problem cnf
  lemmas : Problem atoms

/-- The source judgment ignores the table, the CNF and the proposed lemmas. -/
def Clausified.Unsat (p : Clausified A) : Prop := p.problem.Unsat

/-- The CNF followed by the proposed lemmas in the table's numbering. -/
def Clausified.strengthened (p : Clausified A) : SAT.CNF := p.cnf ++ abstract p.atoms p.lemmas

def Clausified.obligations (p : Clausified A) : List (Obligation A) := emit p.strengthened p.lemmas

end Silmaril.Logic.Smt.DPLLT.Mixed
