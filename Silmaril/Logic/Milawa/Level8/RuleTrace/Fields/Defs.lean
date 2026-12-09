module

public import Silmaril.Logic.Milawa.World.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Match.Defs
public import Silmaril.Logic.Milawa.Level8.TraceHeader.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.RuleTrace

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

/-- CREWRITE-RULE's decoded parent and ordered immediate child headers.
The type supplies the method and two-element extras tuple. -/
structure ConditionalStep where
  app : Application
  children : List TraceHeader
  deriving Repr

def hypothesisHeader (box : Hypbox) (term : Term) : TraceHeader :=
  ⟨box, term, truthTerm, true⟩

def ConditionalStep.expectedChildren (step : ConditionalStep) : List TraceHeader :=
  step.app.hypotheses.map (hypothesisHeader step.app.target.box)

/-- Matching the complete headers checks the source hypbox, mode, ordered
instantiated LHSs and quoted T RHSs. The recursive compiler checks descendants. -/
def ConditionalStep.sourceGuard (step : ConditionalStep) (ctx : Context) : Bool :=
  step.app.sourceGuard ctx && (step.children == step.expectedChildren) &&
    step.children.all (·.atbl ctx)

end Silmaril.Milawa.Level8.RuleTrace
