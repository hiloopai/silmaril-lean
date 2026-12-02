module

public import Silmaril.Logic.Milawa.Level5.Propositional.Defs

@[expose] public section

namespace Silmaril.Milawa.Level5.Fixed

open Formula (pequal pnot por)

inductive Relation where
  | equal
  | iff
  deriving DecidableEq, Repr

def Relation.name : Relation → String
  | .equal => "EQUAL"
  | .iff => "IFF"

inductive IfRule where
  | nilBranch
  | trueBranch
  | combined
  | sameTarget
  deriving DecidableEq, Repr

structure Conditional where
  a₁ : Term
  b₁ : Term
  c₁ : Term
  a₂ : Term
  b₂ : Term
  c₂ : Term
  deriving Repr

def conditional (a b c : Term) : Term := call "IF" [a, b, c]

def negated (a : Term) : Term := call "NOT" [a]

def splitIf : Term → Option (Term × Term × Term)
  | .call "IF" (.cons a (.cons b (.cons c .nil))) => some (a, b, c)
  | _ => none

def splitEquation (name : String) : Formula → Option (Term × Term)
  | .pequal (.call f (.cons a (.cons b .nil))) (.quote (.symbol "T")) =>
    if f = name then some (a, b) else none
  | _ => none

def Conditional.premises (rule : IfRule) (rel : Relation) (d : Conditional) : List Formula :=
  let test := equation "IFF" d.a₁ d.a₂
  let yes := equation rel.name d.b₁ d.b₂
  let no := equation rel.name d.c₁ d.c₂
  match rule with
  | .nilBranch => [equation "IFF" d.a₁ nil, no]
  | .trueBranch => [test, literal d.a₂, yes]
  | .combined =>
    [test, por (literal (negated d.a₂)) yes, por (literal d.a₂) no]
  | .sameTarget =>
    [test, por (literal (negated d.a₂)) yes, por (literal d.a₂) (equation rel.name d.c₁ d.b₂)]

def Conditional.result (rule : IfRule) (rel : Relation) (d : Conditional) : Formula :=
  equation rel.name (conditional d.a₁ d.b₁ d.c₁)
    (match rule with
     | .nilBranch => d.c₂
     | .trueBranch | .sameTarget => d.b₂
     | .combined => conditional d.a₂ d.b₂ d.c₂)

def dropDisjunct (disjoined : Bool) (f : Formula) : Option (Option Formula × Formula) :=
  if disjoined then
    match f with
    | .por p g => some (some p, g)
    | _ => none
  else some (none, f)

/-- Only the unmentioned branch supplied as a term in the two special cases
has a local arity-table check. Other terms are recovered from the premises. -/
def Conditional.suppliedTermOk (ctx : Context) (rule : IfRule) (d : Conditional) : Bool :=
  match rule with
  | .nilBranch => d.b₁.wellFormed ctx.hasArity (fun _ => true)
  | .trueBranch => d.c₁.wellFormed ctx.hasArity (fun _ => true)
  | .combined | .sameTarget => true

def parseConditional (rule : IfRule) (rel : Relation) (disjoined : Bool)
    (claim : Formula) (premises : List Formula) : Option (Option Formula × Conditional) := do
  let (p, result) ← dropDisjunct disjoined claim
  let (lhs, rhs) ← splitEquation rel.name result
  let (a₁, b₁, c₁) ← splitIf lhs
  match rule with
  | .nilBranch => pure (p, ⟨a₁, b₁, c₁, nil, rhs, rhs⟩)
  | .combined =>
    let (a₂, b₂, c₂) ← splitIf rhs
    pure (p, ⟨a₁, b₁, c₁, a₂, b₂, c₂⟩)
  | .trueBranch | .sameTarget =>
    let first ← premises.head?
    let (_, first) ← dropDisjunct disjoined first
    let (_, a₂) ← splitEquation "IFF" first
    pure (p, ⟨a₁, b₁, c₁, a₂, rhs, rhs⟩)

def conditionalOk (ctx : Context) (rule : IfRule) (rel : Relation) (disjoined : Bool)
    (claim : Formula) (premises : List Formula) : Bool :=
  match parseConditional rule rel disjoined claim premises with
  | none => false
  | some (p, d) =>
    decide (claim = withDisjunct p (d.result rule rel) ∧
      premises = (d.premises rule rel).map (withDisjunct p)) &&
    d.suppliedTermOk ctx rule

structure Split where
  a : Term
  b : Term
  c : Term
  target : Term
  p : Formula
  q : Option Formula

def Split.result (d : Split) : Formula :=
  match d.q with
  | none => por (literal d.target) d.p
  | some q => por (por (literal d.target) d.p) q

def Split.branch (d : Split) (u v : Formula) : Formula :=
  match d.q with
  | none => por (por u v) d.p
  | some q => por (por u (por v d.p)) q

def Split.premises (d : Split) : List Formula :=
  [d.branch (literal (negated d.a)) (literal (negated d.b)),
   d.branch (literal d.a) (literal (negated d.c)),
   pequal d.target (negated (conditional d.a d.b d.c))]

def parseSplit (withSuffix : Bool) (claim : Formula) (premises : List Formula) : Option Split := do
  let [_, _, pequal target (.call "NOT" (.cons body .nil))] := premises | none
  let (a, b, c) ← splitIf body
  if withSuffix then
    let por (por _ p) q := claim | none
    pure ⟨a, b, c, target, p, some q⟩
  else
    let por _ p := claim | none
    pure ⟨a, b, c, target, p, none⟩

def splitOk (withSuffix : Bool) (claim : Formula) (premises : List Formula) : Bool :=
  match parseSplit withSuffix claim premises with
  | none => false
  | some d => decide (claim = d.result ∧ premises = d.premises)

end Silmaril.Milawa.Level5.Fixed
