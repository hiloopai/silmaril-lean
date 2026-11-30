module

public import Silmaril.ProofFormats.DaslSyntax.Defs
public import Silmaril.ProofFormats.ProblemRepresentation.Concrete.Defs
public import Silmaril.Logic.SAT.LRAT.Defs

/-! A proposed Silmaril SAT profile over expanded DASL values. A tagged
`["cnf", clause₁, …, clauseₙ]` contains ordered lists of canonical signed
decimal strings for nonzero literals. The tag stays inline. -/

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat

open Silmaril.Formats (PER)
open Silmaril.Formats.Dasl (Value)
open Silmaril.Logic.SAT (CNF Clause Lit)
open Silmaril.Logic.SAT.LRAT (Step check)
open Silmaril.Logic.Smt (SE)

def ZeroFree (formula : CNF) : Prop := ∀ clause ∈ formula, (0 : Lit) ∉ clause

def slots : DaslSyntax.InlinePrefix := fun path _ => if path.isEmpty then 1 else 0

def clauseForm (clause : Clause) : SE := .list (clause.map fun lit => .atom lit.repr)

def formulaForm (formula : CNF) : SE :=
  (DaslSyntax.taggedList "cnf").encode (formula.map clauseForm)

/-- The syntax writer has a round trip exactly on zero-free formulas. -/
def write (policy : DaslSyntax.Placement) (formula : CNF) : Value :=
  DaslSyntax.render slots policy (formulaForm formula)

def readLit? : SE → Option Lit
  | .atom token => do
    let lit ← token.toInt?
    if lit ≠ 0 ∧ lit.repr = token then some lit else none
  | .list _ => none

def readClause? : SE → Option Clause
  | .list items => items.mapM readLit?
  | .atom _ => none

def readForm? (form : SE) : Option CNF :=
  ((DaslSyntax.taggedList "cnf").decode? form).bind (List.mapM readClause?)

/-- Recover the ordered CNF after opening expanded object wrappers. -/
def read? (value : Value) : Option CNF := (DaslSyntax.read value).bind readForm?

/-- The left input is an expanded value and the right input is DIMACS text. -/
def decode? : Value ⊕ String → Option CNF
  | .inl value => read? value
  | .inr text => Dimacs.parse? text

def per : PER (Value ⊕ String) := PER.ofDecoder decode?

/-- Replay a trace on the decoded database. A failed decode rejects. -/
def checkLrat (raw : Value ⊕ String) (trace : List Step) : Bool :=
  (decode? raw).any (fun formula => check formula trace)

end Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat
