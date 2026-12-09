module

public import Silmaril.Logic.Milawa.Level8.TraceHeader.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.Congruence

inductive Kind where
  | equivByArgs
  | lambdaEquivByArgs
  deriving DecidableEq, Repr

/-- The shared function name or the identical lambda formals and body. -/
inductive Head where
  | named (name : String)
  | lambda (formals : List String) (body : Term)
  deriving DecidableEq, Repr

def Head.apply : Head → Arguments → Term
  | .named name => .call name
  | .lambda formals body => .lambda formals body

def Head.kind : Head → Kind
  | .named _ => .equivByArgs
  | .lambda .. => .lambdaEquivByArgs

def Kind.head? : Kind → Term → Option Head
  | .equivByArgs, .call name _ => some (.named name)
  | .lambdaEquivByArgs, .lambda formals body _ => some (.lambda formals body)
  | _, _ => none

/-- The immediate typed fields read by the two source congruence recognizers. -/
structure Step where
  kind : Kind
  target : TraceHeader
  children : List TraceHeader
  extras : Object := .nil
  deriving Repr

def Step.leftArgs (step : Step) : Arguments :=
  Arguments.ofList (step.children.map TraceHeader.lhs)

def Step.rightArgs (step : Step) : Arguments :=
  Arguments.ofList (step.children.map TraceHeader.rhs)

def Step.recognizes (step : Step) : Bool :=
  (step.extras == .nil) &&
    step.children.all (fun child => !child.iffp && (child.box == step.target.box)) &&
    match step.kind.head? step.target.lhs with
    | none => false
    | some head =>
      (step.target.lhs == head.apply step.leftArgs) &&
        (step.target.rhs == head.apply step.rightArgs)

/-- The source recognizer field equations on typed immediate headers. -/
def Step.FieldsMatch (step : Step) : Prop :=
  step.extras = .nil ∧
    (∀ child ∈ step.children, child.iffp = false ∧ child.box = step.target.box) ∧
    ∃ head : Head, head.kind = step.kind ∧ step.target.lhs = head.apply step.leftArgs ∧
      step.target.rhs = head.apply step.rightArgs

/-- Local source field conditions, including the immediately available
trace syntax and arity checks. -/
def Step.sourceGuard (step : Step) (ctx : Context) : Bool :=
  step.recognizes && step.target.atbl ctx && step.children.all (·.atbl ctx)

end Silmaril.Milawa.Level8.Congruence
