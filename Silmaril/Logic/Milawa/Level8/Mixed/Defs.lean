module

public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level8.Witness.Defs

/-! Concrete Level 8 recursion over the existing typed wrapper and local
rewrite builders. -/

@[expose] public section

namespace Silmaril.Milawa.Level8.Mixed

open Silmaril.Milawa.ClauseRules

/-- Only local rewrite evaluation uses the definition spine in the outer
envelope. The caller's arities and proof tables remain the live tables. -/
def localContext (ctx : Context) (defs : List Definition) : Context :=
  { ctx with definitions := defs }

/-- The actual source guard on ordered claims, before child proof checking. -/
def compileTraceGuard (ctx : Context) (claim : Formula) (children : List Formula)
    (trace : Trace) : Bool :=
  claim.syntaxOk && trace.guard ctx && (claim == trace.formula) &&
    (children == keepLast trace.forced)

/-- The optional residual and then the exact deduplicated forced claims
are kept in their source order. -/
def compileCcstepsGuard (ctx : Context) (claim : Formula) (children : List Formula) :
    List CcStep → Bool
  | [] => false
  | first :: rest =>
    claim.syntaxOk && first.guard ctx && rest.all (CcStep.guard · ctx) &&
      compatibleFrom first.originalGoal rest &&
      (claim == (rest.getLast?.getD first).originalGoal) &&
      (children == (ccstepPremises first rest).ordered)

def localChecks (ctx : Context) : Wrapper.LocalChecks Trace (List CcStep) :=
  { compileTrace := fun env => compileTraceGuard
      { ctx with definitions := env.defs, arities := env.arities, theorems := env.theorems }
    ccstepList := fun env => compileCcstepsGuard
      { ctx with definitions := env.defs, arities := env.arities, theorems := env.theorems } }

abbrev Extras := Wrapper.StepExtras Level1.Extras Trace (List CcStep)

/-- The lower fallback is the concrete Level 7 dispatcher, whose
predecessor here is the actual Level 1 primitive step. -/
def sourceStep (ctx : Context) (defs : List Definition) (method : Level1.Method)
    (claim : Formula) (children : List Formula) (extras : Extras) : Bool :=
  Wrapper.step Level1.step (localChecks ctx) ctx defs method claim children extras

/-- The independent EqTrace recipe-input checks cover membership,
arity and substitution premises at the selected primitive rule sites.
Recipe existence follows from the source guard. -/
def assumptionsInputsOk (ctx : Context) (h : TraceHeader) (extras : EqTrace.Tree) : Bool :=
  match assumptionsRecipe h extras with
  | some recipe => recipe.inputsOk ctx
  | none => true

def contradictionInputsOk (ctx : Context) (box : Hypbox) (extras : EqTrace.Tree) : Bool :=
  match ccstepRefutation box extras with
  | some ⟨_, recipe⟩ => recipe.inputsOk ctx
  | none => true

mutual
  def traceInputsOk (ctx : Context) : Trace → Bool
    | .leaf .. | .negativeIf .. | .ground .. => true
    | .transitivity _ first second | .specialIf _ _ first second =>
      traceInputsOk ctx first && traceInputsOk ctx second
    | .weakening _ child | .not _ child _ => traceInputsOk ctx child
    | .assumptions h extras => assumptionsInputsOk ctx h extras
    | .congruence _ _ children => traceListInputsOk ctx children

  def traceListInputsOk (ctx : Context) : List Trace → Bool
    | [] => true
    | child :: rest => traceInputsOk ctx child && traceListInputsOk ctx rest
end

def ccstepInputsOk (ctx : Context) (step : CcStep) : Bool :=
  match step.evidence with
  | .rewrite trace => traceInputsOk ctx trace
  | .contradiction extras => contradictionInputsOk ctx step.box extras

def inputsOk (ctx : Context) : Extras → Bool
  | .compileTrace trace => traceInputsOk ctx trace
  | .ccstepList steps => steps.all (ccstepInputsOk ctx)
  | .inherited _ | .malformed => true

def checkStep (ctx : Context) (defs : List Definition) (method : Level1.Method)
    (claim : Formula) (children : List Formula) (extras : Extras) : Bool :=
  sourceStep ctx defs method claim children extras && inputsOk (localContext ctx defs) extras

inductive Core where
  | node (method : Level1.Method) (claim : Formula) (children : List Core) (extras : Extras)

def Core.claim : Core → Formula
  | .node _ claim _ _ => claim

mutual
  def appealp : Core → Bool
    | .node _ claim children _ => claim.syntaxOk && appealListp children

  def appealListp : List Core → Bool
    | [] => true
    | child :: rest => appealp child && appealListp rest
end

mutual
  /-- The node selects one local step. All child appeals use active
  Level 8 recursion, including children of inherited steps. -/
  def checkTree (ctx : Context) (defs : List Definition) : Core → Bool
    | .node method claim children extras =>
      checkStep ctx defs method claim (children.map Core.claim) extras && checkForest ctx defs children

  def checkForest (ctx : Context) (defs : List Definition) : List Core → Bool
    | [] => true
    | child :: rest => checkTree ctx defs child && checkForest ctx defs rest
end

abbrev Appeal := Wrapper.Appeal Core

def coreChecks : Wrapper.CoreChecks Core := ⟨Core.claim, appealp, checkTree⟩

def proofp (ctx : Context) (input : Appeal) : Bool :=
  Wrapper.proofp coreChecks ctx input

def level : Level Appeal where
  check ctx appeal := if proofp ctx appeal then some appeal.claim else none

end Silmaril.Milawa.Level8.Mixed
