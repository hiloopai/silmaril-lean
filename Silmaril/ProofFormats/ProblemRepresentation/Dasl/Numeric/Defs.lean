module

public import Silmaril.Logic.Concrete.SExp.Defs
public import Silmaril.Logic.LinArith.Optimization.Defs
public import Silmaril.ProofFormats.DaslSyntax.Defs
public import Silmaril.ProofFormats.ProblemRepresentation.Defs

/-! Proposed Silmaril conventions for sparse rational LP and all-integer ILP
over expanded DASL string/list values. -/

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric

open Silmaril.Formats (PER)
open Silmaril.Formats.Dasl (Value)
open Silmaril.Logic.Concrete.SExp (num num?)
open Silmaril.Logic.LinArith
open Optimization (Minimization Objective StandardProblem)
open Silmaril.Logic.Smt (SE)

/-- The profile tag chooses the domain of every variable. -/
inductive Domain where
  | lp
  | ilp

def Domain.tag : Domain → String
  | .lp => "lp"
  | .ilp => "ilp"

def Domain.Assignment : Domain → Type
  | .lp => ℕ → ℚ
  | .ilp => Integer.Assignment

/-- Divide every stored numerator, including the bound, by the same positive
denominator. Duplicate indices and explicit zero entries are retained. -/
structure Row where
  numerators : Ineq
  denominator : ℕ
  positive : 0 < denominator

def Row.Satisfies (row : Row) (x : ℕ → ℚ) : Prop :=
  row.numerators.eval x / (row.denominator : ℚ) ≤
    (row.numerators.bound : ℚ) / (row.denominator : ℚ)

structure Problem where
  rows : List Row
  objective : Objective

/-- Clear each row's positive denominator. Keep the objective in its original units. -/
def Problem.toSource (p : Problem) : Optimization.Problem :=
  ⟨p.rows.map Row.numerators, p.objective⟩

/-- Present any source problem using denominator one for its integer rows. -/
def Problem.ofSource (p : Optimization.Problem) : Problem :=
  ⟨p.rows.map (fun row => ⟨row, 1, Nat.zero_lt_one⟩), p.objective⟩

def Domain.minimization (domain : Domain) (p : Problem) : Minimization domain.Assignment :=
  match domain with
  | .lp => p.toSource.lp
  | .ilp => p.toSource.ilp

def Domain.standard (domain : Domain) (p : StandardProblem) : Minimization domain.Assignment :=
  match domain with
  | .lp => p.lp
  | .ilp => p.ilp

def signed (n : ℤ) : SE := .atom n.repr

def readSigned? : SE → Option ℤ
  | .atom token => do
    let n ← token.toInt?
    if n.repr = token then some n else none
  | .list _ => none

def entryForm (entry : ℕ × ℤ) : SE := .list [num entry.1, signed entry.2]

def readEntry? : SE → Option (ℕ × ℤ)
  | .list [index, coefficient] => return (← num? index, ← readSigned? coefficient)
  | _ => none

def rowForm (row : Row) : SE :=
  .list (.atom "le" :: num row.denominator :: signed row.numerators.bound ::
    row.numerators.coeffs.map entryForm)

def readRow? : SE → Option Row
  | .list (.atom "le" :: denom :: bound :: entries) => do
    let d ← num? denom
    if positive : 0 < d then
      return ⟨⟨← entries.mapM readEntry?, ← readSigned? bound⟩, d, positive⟩
    else none
  | _ => none

def objectiveForm (objective : Objective) : SE :=
  .list (.atom "min" :: num objective.denominator :: objective.coeffs.map entryForm)

def readObjective? : SE → Option Objective
  | .list (.atom "min" :: denom :: entries) => do
    let d ← num? denom
    if positive : 0 < d then
      return ⟨← entries.mapM readEntry?, d, positive⟩
    else none
  | _ => none

def problemForm (domain : Domain) (p : Problem) : SE :=
  (DaslSyntax.taggedList domain.tag).encode (objectiveForm p.objective :: p.rows.map rowForm)

def readForm? (domain : Domain) (form : SE) : Option Problem := do
  let objective :: rows ← (DaslSyntax.taggedList domain.tag).decode? form | none
  return ⟨← rows.mapM readRow?, ← readObjective? objective⟩

/-- The root tag and each row, objective and entry's scalar metadata stay inline. -/
def slots : DaslSyntax.InlinePrefix := fun path tag =>
  if path.isEmpty then 1 else if tag = "le" then 3 else 2

def write (domain : Domain) (policy : DaslSyntax.Placement) (p : Problem) : Value :=
  DaslSyntax.render slots policy (problemForm domain p)

/-- Recover the numeric profile after opening any expanded object wrappers. -/
def read? (domain : Domain) (value : Value) : Option Problem :=
  (DaslSyntax.read value).bind (readForm? domain)

def decodeSource? (domain : Domain) (value : Value) : Option Optimization.Problem :=
  (read? domain value).map Problem.toSource

def decodeMinimization? (domain : Domain) (value : Value) : Option (Minimization domain.Assignment) :=
  (read? domain value).map domain.minimization

/-- Exact decoded profile equality, including the stored rational scales. -/
def per (domain : Domain) : PER Value := PER.ofDecoder (read? domain)

/-- Feasibility refinement uses the same assignment on both sides. -/
def refines (domain : Domain) : Value → Value → Prop :=
  DecodedRefines (fun p => (domain.minimization p).satisfies) (read? domain)

end Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric
