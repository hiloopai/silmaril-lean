module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
public import Silmaril.Logic.Milawa.Level8.Congruence.Fields.Defs
public import Silmaril.Logic.Milawa.Level8.Ground.Evaluator.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Fields.Defs
public import Silmaril.Logic.Milawa.Level8.RewriteIf.Fields.Defs
public import Silmaril.Logic.Milawa.RulePremises.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8

/-- The ordered EqTrace is the reverse of the ASSUMPTIONS trace. -/
def TraceHeader.reversedEndpoints (trace : TraceHeader) : EqTrace.Endpoints :=
  ⟨trace.rhs, trace.lhs, trace.iffp⟩

def ifTerm (test yes no : Term) : Term :=
  .call "IF" (.cons test (.cons yes (.cons no .nil)))

def notTerm (arg : Term) : Term := .call "NOT" (.cons arg .nil)

def betaMatches (lhs rhs : Term) : Bool :=
  match lhs with
  | .lambda formals body actuals => body.substitute (formals.zip actuals.toList) == rhs
  | _ => false

inductive LeafMethod where
  | fail | beta | force
  deriving DecidableEq, Repr

def LeafMethod.name : LeafMethod → String
  | .fail => "FAIL"
  | .beta => "BETA-REDUCTION"
  | .force => "FORCE"

def LeafMethod.guard (method : LeafMethod) (header : TraceHeader) : Bool :=
  match method with
  | .fail => header.lhs == header.rhs
  | .beta => betaMatches header.lhs header.rhs
  | .force => header.iffp && (header.rhs == truthTerm)

def notResult (arg : Term) : Term :=
  if arg = truthTerm then nilTerm else
  if arg = nilTerm then truthTerm else notTerm arg

/-- Source IF child order is condition, selected branch. The unselected arm
is retained so the complete parent LHS can be checked. -/
inductive IfBranch where
  | nil (unselected : Term)
  | truth (unselected : Term) (value : Object)
  deriving DecidableEq, Repr

def IfBranch.lhs (branch : IfBranch) (condition selected : Term) : Term :=
  match branch with
  | .nil unselected => ifTerm condition unselected selected
  | .truth unselected _ => ifTerm condition selected unselected

def IfBranch.conditionRhs : IfBranch → Term
  | .nil _ => nilTerm
  | .truth _ value => .quote value

def IfBranch.valueOk : IfBranch → Bool
  | .nil _ => true
  | .truth _ value => value != .nil

/-- Typed projection of the supported trace nodes. Constructors enforce the
tag and ordered child count. ASSUMPTIONS, GROUND and rule traces carry their
typed extras. NOT ignores extras. The other methods require NIL. -/
inductive Trace where
  | leaf (header : TraceHeader) (method : LeafMethod)
  | transitivity (header : TraceHeader) (first second : Trace)
  | weakening (header : TraceHeader) (child : Trace)
  | specialIf (header : TraceHeader) (branch : IfBranch) (condition selected : Trace)
  | not (header : TraceHeader) (child : Trace) (extras : Object)
  | negativeIf (header : TraceHeader) (arg : Term)
  | assumptions (header : TraceHeader) (extras : EqTrace.Tree)
  | ground (header : TraceHeader) (depth : Nat)
  | unconditionalRule (app : RuleTrace.Application)
  | conditionalRule (app : RuleTrace.Application) (children : List Trace)
  | unconditionalIfSame (header : TraceHeader) (test : Term) (yes no : Trace)
  | rewriteIf (header : TraceHeader) (kind : RewriteIf.ThreeKind) (test yes no : Trace)
  | congruence (header : TraceHeader) (kind : Congruence.Kind) (children : List Trace)
  deriving Repr

def Trace.header : Trace → TraceHeader
  | .leaf h _ | .transitivity h _ _ | .weakening h _ | .specialIf h _ _ _
  | .not h _ _ | .negativeIf h _ | .assumptions h _ | .ground h _ | .congruence h _ _
  | .unconditionalIfSame h _ _ _ | .rewriteIf h _ _ _ _ => h
  | .unconditionalRule app | .conditionalRule app _ => app.target

def Trace.method : Trace → String
  | .leaf _ method => method.name
  | .transitivity .. => "TRANSITIVITY"
  | .weakening .. => "WEAKENING"
  | .specialIf _ (.nil _) .. => "IF-SPECIALCASE-NIL"
  | .specialIf _ (.truth _ _) .. => "IF-SPECIALCASE-T"
  | .not .. => "NOT"
  | .negativeIf .. => "NEGATIVE-IF"
  | .assumptions .. => "ASSUMPTIONS"
  | .ground .. => "GROUND"
  | .unconditionalRule .. => "UREWRITE-RULE"
  | .conditionalRule .. => "CREWRITE-RULE"
  | .unconditionalIfSame .. => "UREWRITE-IF-SPECIALCASE-SAME"
  | .rewriteIf _ kind _ _ _ => kind.name
  | .congruence _ .equivByArgs _ => "EQUIV-BY-ARGS"
  | .congruence _ .lambdaEquivByArgs _ => "LAMBDA-EQUIV-BY-ARGS"

def congruenceStep (header : TraceHeader) (kind : Congruence.Kind) (children : List Trace) :
    Congruence.Step :=
  ⟨kind, header, children.map Trace.header, .nil⟩

def conditionalRuleStep (app : RuleTrace.Application) (children : List Trace) :
    RuleTrace.ConditionalStep :=
  ⟨app, children.map Trace.header⟩

def rewriteIfStep (header : TraceHeader) (test : RewriteIf.Test) (yes no : Trace) :
    RewriteIf.Step :=
  ⟨header, test, yes.header, no.header⟩

def Trace.formula (trace : Trace) : Formula := trace.header.formula

/-- The pinned source's fast-merge on proper lists. Children's forced
goals must retain this order until last-occurrence deduplication. -/
def mergeForced (left right : List Formula) : List Formula :=
  match left, right with
  | [], _ => right
  | _, [] => left
  | head :: tail, _ :: _ => tail.reverse ++ head :: right

mutual
  def Trace.forced : Trace → List Formula
    | .leaf h .force => [h.formula]
    | .transitivity _ first second | .specialIf _ _ first second =>
      mergeForced first.forced second.forced
    | .unconditionalIfSame _ _ yes no => mergeForced yes.forced no.forced
    | .rewriteIf _ _ test yes no => mergeForced test.forced (mergeForced yes.forced no.forced)
    | .weakening _ child | .not _ child _ => child.forced
    | .congruence _ _ children | .conditionalRule _ children => Trace.forcedList children
    | _ => []

  def Trace.forcedList : List Trace → List Formula
    | [] => []
    | child :: rest => mergeForced child.forced (Trace.forcedList rest)
end

def transitivityMatches (h first second : TraceHeader) : Bool :=
  (first.iffp == h.iffp) && (second.iffp == h.iffp) &&
    (first.box == h.box) && (second.box == h.box) &&
    (first.lhs == h.lhs) && (first.rhs == second.lhs) && (second.rhs == h.rhs)

def weakeningMatches (h child : TraceHeader) : Bool :=
  (child.box.left == []) && (child.box.right == []) &&
    (child.iffp == h.iffp) && (child.lhs == h.lhs) && (child.rhs == h.rhs)

def ifMatches (h : TraceHeader) (branch : IfBranch) (condition selected : TraceHeader) : Bool :=
  (condition.box == h.box) && (selected.box == h.box) &&
    condition.iffp && (selected.iffp == h.iffp) &&
    (condition.rhs == branch.conditionRhs) && branch.valueOk &&
    (h.lhs == branch.lhs condition.lhs selected.lhs) && (h.rhs == selected.rhs)

def notMatches (h child : TraceHeader) : Bool :=
  (child.box == h.box) && child.iffp &&
    (h.lhs == notTerm child.lhs) && (h.rhs == notResult child.rhs)

def negativeIfMatches (h : TraceHeader) (arg : Term) : Bool :=
  (h.lhs == ifTerm arg nilTerm truthTerm) && (h.rhs == notTerm arg)

mutual
  /-- Typed source field checks, with no inspection of generated appeals. -/
  def Trace.guard : Trace → Context → Bool
    | .leaf h method, ctx => h.atbl ctx && method.guard h
    | .transitivity h first second, ctx =>
      h.atbl ctx && first.guard ctx && second.guard ctx &&
        transitivityMatches h first.header second.header
    | .weakening h child, ctx =>
      h.atbl ctx && child.guard ctx && weakeningMatches h child.header
    | .specialIf h branch condition selected, ctx =>
      h.atbl ctx && condition.guard ctx && selected.guard ctx &&
        ifMatches h branch condition.header selected.header
    | .not h child _, ctx => h.atbl ctx && child.guard ctx && notMatches h child.header
    | .negativeIf h arg, ctx => h.atbl ctx && negativeIfMatches h arg
    | .assumptions h extras, ctx =>
      h.atbl ctx && (extras.ends == h.reversedEndpoints) && EqTrace.sourceGuard ctx h.box extras
    | .ground h depth, ctx => h.atbl ctx && Ground.recognizes ctx depth h.lhs h.rhs h.iffp
    | .congruence h kind children, ctx =>
      h.atbl ctx && Trace.guards children ctx && (congruenceStep h kind children).recognizes
    | .unconditionalRule app, ctx => app.unconditionalGuard ctx
    | .conditionalRule app children, ctx =>
      (conditionalRuleStep app children).sourceGuard ctx && Trace.guards children ctx
    | .unconditionalIfSame h term yes no, ctx =>
      (rewriteIfStep h (.reflexive term) yes no).sourceGuard ctx && yes.guard ctx && no.guard ctx
    | .rewriteIf h kind test yes no, ctx =>
      (rewriteIfStep h (.rewritten kind test.header) yes no).sourceGuard ctx &&
        test.guard ctx && yes.guard ctx && no.guard ctx

  def Trace.guards : List Trace → Context → Bool
    | [], _ => true
    | child :: rest, ctx => child.guard ctx && Trace.guards rest ctx
end

/-- Exactly the negative encodings whose source `negative-term-guts` is NIL. -/
def negativeNil : Term → Bool
  | .call "NOT" (.cons (.quote (.symbol "NIL")) .nil)
  | .call "IF" (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "NIL"))
      (.cons (.quote (.symbol "T")) .nil)))
  | .call "EQUAL" (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "NIL")) .nil))
  | .call "IFF" (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "NIL")) .nil)) => true
  | _ => false

def obvious (term : Term) : Bool :=
  match term with
  | .quote value => value != .nil
  | _ => negativeNil term

/-- The source ccstep stores exactly one of a contradiction and a rewrite trace. -/
inductive StepEvidence where
  | rewrite (trace : Trace)
  | contradiction (trace : EqTrace.Tree)
  deriving Repr

structure CcStep where
  term : Term
  box : Hypbox
  evidence : StepEvidence
  deriving Repr

def CcStep.guard (step : CcStep) (ctx : Context) : Bool :=
  termAtbl ctx step.term && step.box.atbl ctx &&
    match step.evidence with
    | .rewrite trace =>
      trace.header.iffp && (trace.header.lhs == step.term) && (trace.header.box == step.box) && trace.guard ctx
    | .contradiction trace =>
      trace.guard ctx step.box && EqTrace.contradictionGuard trace.ends

def CcStep.originalGoal (step : CcStep) : Formula :=
  let todo := Level1.disjoin (literal step.term) (step.box.left.map literal)
  match clause step.box.right with
  | none => todo
  | some right => .por todo right

def CcStep.residualGoal (step : CcStep) : Option Formula :=
  match step.evidence with
  | .contradiction _ => none
  | .rewrite trace =>
    if obvious trace.header.rhs then none else
      some (under (clause step.box.left)
        (Level1.disjoin (literal trace.header.rhs) (step.box.right.map literal)))

def CcStep.forcedGoals (step : CcStep) : List Formula :=
  match step.evidence with
  | .rewrite trace => trace.forced
  | .contradiction _ => []

/-- The result of each earlier step must match the goal already supplied by
the later step. Closed steps have no residual and cannot occur here. -/
inductive CompatibleFrom : Formula → List CcStep → Prop
  | nil (f : Formula) : CompatibleFrom f []
  | cons {goal : Formula} {step : CcStep} {rest : List CcStep} :
      step.residualGoal = some goal → CompatibleFrom step.originalGoal rest →
      CompatibleFrom goal (step :: rest)

/-- The list is in builder order, so a closed step is possible only at the head. -/
def compatibleFrom (goal : Formula) : List CcStep → Bool
  | [] => true
  | step :: rest => (step.residualGoal == some goal) && compatibleFrom step.originalGoal rest

inductive Payload where
  | ccsteps (steps : List CcStep)
  | compileTrace (trace : Trace)
  deriving Repr

def Payload.method : Payload → String
  | .ccsteps _ => "RW.CCSTEP-LIST-BLDR"
  | .compileTrace _ => "RW.COMPILE-TRACE"

structure RuleAppeal where
  method : String
  conclusion : Formula
  children : List Level1.Appeal
  payload : Payload
  deriving Repr

def ccstepPremises (first : CcStep) (rest : List CcStep) : RulePremises Formula :=
  ⟨first.residualGoal, keepLast (first.forcedGoals ++ rest.flatMap CcStep.forcedGoals)⟩

/-- Local source guard on the supported typed fragment. Predecessor child
proof checking and the public Level 8 adapter have separate contracts. -/
def RuleAppeal.sourceGuard (input : RuleAppeal) (ctx : Context) : Bool :=
  let conclusions := input.children.map Level1.Appeal.claim
  (input.method == input.payload.method) && input.conclusion.syntaxOk &&
    match input.payload with
    | .compileTrace trace =>
      trace.guard ctx && (input.conclusion == trace.formula) &&
        (conclusions == keepLast trace.forced)
    | .ccsteps [] => false
    | .ccsteps (first :: rest) =>
      first.guard ctx && rest.all (CcStep.guard · ctx) && compatibleFrom first.originalGoal rest &&
        (input.conclusion == (rest.getLast?.getD first).originalGoal) &&
        (conclusions == (ccstepPremises first rest).ordered)

end Silmaril.Milawa.Level8
