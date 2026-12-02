module

public import Silmaril.Logic.Milawa.World.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Match.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.RuleTrace

open Inference
open Level1 (Appeal)
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

/-- Shared, decoded (rule, sigma) extras and parent trace fields. The method
and subtrace fields are supplied by the unconditional or conditional entry. -/
structure Application where
  target : TraceHeader
  rule : Rule
  sigma : Substitution
  deriving Repr

def Application.fieldsOk (app : Application) : Bool :=
  app.rule.shapeOk && substitutionOk app.sigma &&
    ((app.rule.equiv == "EQUAL") || ((app.rule.equiv == "IFF") && app.target.iffp)) &&
    patternMatches app.rule.lhs app.target.lhs app.sigma &&
    (app.rule.rhs.substitute app.sigma == app.target.rhs)

structure Application.Fields (app : Application) : Prop where
  shape : app.rule.shapeOk = true
  sigma : substitutionOk app.sigma = true
  equiv : app.rule.equiv = "EQUAL" ∨ (app.rule.equiv = "IFF" ∧ app.target.iffp = true)
  lhs : PatternInstance app.sigma app.rule.lhs app.target.lhs
  rhs : app.rule.rhs.substitute app.sigma = app.target.rhs

/-- Source SIGMA-ATBLP checks every entry, including shadowed bindings. -/
def sigmaAtbl (ctx : Context) (sigma : Substitution) : Bool :=
  sigma.all (fun (name, term) => variableName name && termAtbl ctx term)

def Application.environmentOk (app : Application) (ctx : Context) : Bool :=
  app.rule.arityOk ctx && app.rule.envOk ctx && sigmaAtbl ctx app.sigma

structure Application.Environment (app : Application) (ctx : Context) : Prop where
  ruleArity : app.rule.arityOk ctx = true
  member : app.rule.formula ∈ ctx.theorems
  sigmaArity : ∀ binding ∈ app.sigma,
    variableName binding.1 = true ∧ termAtbl ctx binding.2 = true

def Application.sourceGuard (app : Application) (ctx : Context) : Bool :=
  app.fieldsOk && app.environmentOk ctx && app.target.atbl ctx

/-- UREWRITE-RULE's decoded entry fixes the method, two-element extras
tuple and NIL subtraces. The rule itself must have NIL hypotheses. -/
def Application.unconditionalGuard (app : Application) (ctx : Context) : Bool :=
  app.sourceGuard ctx && app.rule.hyps.isEmpty

def Application.hypotheses (app : Application) : List Term :=
  app.rule.hyps.map fun hyp => hyp.term.substitute app.sigma

def Application.nonNilClaim (app : Application) : Formula :=
  literal (binary app.rule.equiv app.target.lhs app.target.rhs)

def ruleClause (hyps : List Term) (result : Formula) : Formula :=
  hyps.foldr (fun hyp rest => literal (notTerm hyp) ⋎ rest) result

def Application.instantiatedClause (app : Application) : Formula :=
  ruleClause app.hypotheses app.nonNilClaim

def Application.ruleMode (app : Application) : Bool :=
  app.rule.equiv == "IFF"

def relationTerm (mode : Bool) (lhs rhs : Term) : Term :=
  binary (if mode then "IFF" else "EQUAL") lhs rhs

/-- THEOREM-EQUAL-NIL-OR-T and THEOREM-IFF-NIL-OR-T. -/
def truthCases (mode : Bool) : Formula :=
  let term := relationTerm mode (.var "X") (.var "Y")
  .pequal term nilTerm ⋎ .pequal term truthTerm

/-- THEOREM-IFF-FROM-EQUAL. -/
def iffFromEqual : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  ∼(relation false x y) ⋎ relation true x y

def Application.needsIff (app : Application) : Bool :=
  app.target.iffp && !app.ruleMode

/-- Selected source builder facts, independently of the local recognizer. -/
def Application.OutputFacts (app : Application) (ctx : Context) : Prop :=
  truthCases app.ruleMode ∈ ctx.theorems ∧
    (app.needsIff = true → ctx.hasArity "IFF" 2 = true ∧ iffFromEqual ∈ ctx.theorems)

def Application.outputGuard (app : Application) (ctx : Context) : Bool :=
  ctx.theorems.contains (truthCases app.ruleMode) &&
    (!app.needsIff || (ctx.hasArity "IFF" 2 && ctx.theorems.contains iffFromEqual))

def nonNilToTruth (common : Option Formula) (mode : Bool) (a b : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance (truthCases mode) [("X", a), ("Y", b)]
  consume common (.pequal (relationTerm mode a b) nilTerm) (relation mode a b)
    true proof (addHypbox common rule)

def liftEqualToIff (common : Option Formula) (a b : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance iffFromEqual [("X", a), ("Y", b)]
  consume common (relation false a b) (relation true a b) false proof (addHypbox common rule)

def Application.finish (app : Application) (proof : Appeal) : Appeal :=
  let common := app.target.box.formula
  let result := nonNilToTruth common app.ruleMode app.target.lhs app.target.rhs proof
  if app.needsIff then liftEqualToIff common app.target.lhs app.target.rhs result else result

/-- The witness compiler directly instantiates the rule theorem and adds the
hypbox before the selected EQUAL or IFF conversion. -/
def Application.compileUnconditional (app : Application) : Appeal :=
  app.finish (addHypbox app.target.box.formula (theoremInstance app.rule.formula app.sigma))

end Silmaril.Milawa.Level8.RuleTrace
