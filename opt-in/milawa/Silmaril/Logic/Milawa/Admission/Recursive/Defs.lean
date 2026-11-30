module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs

@[expose] public section

namespace Silmaril.Milawa.Admission.Recursive

mutual
  /-- Conditional tests and recursive actuals evaluate in the old interpretation.
  A lambda may have self-calls in its body or in its actuals. -/
  inductive Body where
    | stable (term : Term)
    | self (args : Arguments)
    | branch (test : Term) (yes no : Body)
    | call (target : String) (args : Actuals)
    | lambdaBody (formals : List String) (body : Body) (actuals : Arguments)
    | lambdaActuals (formals : List String) (body : Term) (actuals : Actuals)
    deriving Repr

  inductive Actuals where
    | nil
    | cons (head : Body) (tail : Actuals)
    deriving Repr
end

def negate (test : Term) : Term := .call "NOT" (.cons test .nil)

def notEquation : Formula :=
  .pequal (negate (.var "X")) (.call "IF" (.ofList [.var "X", .quote .nil, .quote (.symbol "T")]))

mutual
  def Body.term (name : String) : Body → Term
    | .stable term => term
    | .self args => .call name args
    | .branch test yes no => .call "IF" (.ofList [test, yes.term name, no.term name])
    | .call target args => .call target (args.terms name)
    | .lambdaBody formals body actuals => .lambdaApp formals (body.term name) actuals
    | .lambdaActuals formals body actuals => .lambdaApp formals body (actuals.terms name)

  def Actuals.terms (name : String) : Actuals → Arguments
    | .nil => .nil
    | .cons head tail => .cons (head.term name) (tail.terms name)
end

mutual
  def Body.calls : Body → List RecursiveCall
    | .stable _ => []
    | .self args => [⟨args.toList, []⟩]
    | .branch test yes no => addRuler test yes.calls ++ addRuler (negate test) no.calls
    | .call _ args => args.calls
    | .lambdaBody formals body actuals =>
      body.calls.map (RecursiveCall.substitute (formals.zip actuals.toList))
    | .lambdaActuals _ _ actuals => actuals.calls

  def Actuals.calls : Actuals → List RecursiveCall
    | .nil => []
    | .cons head tail => head.calls ++ tail.calls
end

/-- All actuals and rulers use only the enclosing lambda's formals. -/
def callClosedOver (formals : List String) (call : RecursiveCall) : Bool :=
  call.actuals.all (closedOver formals) && call.rulers.all (closedOver formals)

mutual
  def Body.valid (name : String) : Body → Bool
    | .stable term => !term.mentions name
    | .self args => !args.mentions name
    | .branch test yes no => name != "IF" && !test.mentions name && yes.valid name && no.valid name
    | .call target args => target != name && args.valid name
    | .lambdaBody formals body actuals =>
      !actuals.mentions name && lambdaBinderValid formals (body.term name) actuals &&
        body.valid name && body.calls.all (callClosedOver formals)
    | .lambdaActuals formals body actuals =>
      !body.mentions name && lambdaBinderValid formals body (actuals.terms name) && actuals.valid name

  def Actuals.valid (name : String) : Actuals → Bool
    | .nil => true
    | .cons head tail => head.valid name && tail.valid name
end

mutual
  /-- Call-map entries demanded at this valuation, with their original rulers.
  The test depends on the old interpretation, so this list is independent of the
  recursive results. -/
  def Body.demanded (prior : Interpretation) (env : Valuation) : Body → List RecursiveCall
    | .stable _ => []
    | .self args => [⟨args.toList, []⟩]
    | .branch test yes no =>
      if test.eval prior env = .nil then addRuler (negate test) (no.demanded prior env)
      else addRuler test (yes.demanded prior env)
    | .call _ args => args.demanded prior env
    | .lambdaBody formals body actuals =>
      let localEnv := bindValues formals (Term.evalArgs prior env actuals)
      (body.demanded prior localEnv).map (RecursiveCall.substitute (formals.zip actuals.toList))
    | .lambdaActuals _ _ actuals => actuals.demanded prior env

  def Actuals.demanded (prior : Interpretation) (env : Valuation) : Actuals → List RecursiveCall
    | .nil => []
    | .cons head tail => head.demanded prior env ++ tail.demanded prior env
end

mutual
  /-- Select exactly one IF branch. All ordinary application arguments are evaluated. -/
  def Body.eval (prior : Interpretation) (env : Valuation) (self : List Object → Object) :
      Body → Object
    | .stable term => term.eval prior env
    | .self args => self (Term.evalArgs prior env args)
    | .branch test yes no =>
      if test.eval prior env = .nil then no.eval prior env self else yes.eval prior env self
    | .call target args => prior target (args.eval prior env self)
    | .lambdaBody formals body actuals =>
      body.eval prior (bindValues formals (Term.evalArgs prior env actuals)) self
    | .lambdaActuals formals body actuals =>
      body.eval prior (bindValues formals (actuals.eval prior env self))

  def Actuals.eval (prior : Interpretation) (env : Valuation) (self : List Object → Object) :
      Actuals → List Object
    | .nil => []
    | .cons head tail => head.eval prior env self :: tail.eval prior env self
end

mutual
  def compileBody (name : String) (body : Term) : Except String Body :=
    if !body.mentions name then .ok (.stable body) else
    match body with
    | .call "IF" (.cons test (.cons yes (.cons no .nil))) =>
      if test.mentions name then .error "self-call in IF test"
      else return .branch test (← compileBody name yes) (← compileBody name no)
    | .call target args =>
      if target = name then
        if args.mentions name then .error "nested self-call in recursive actuals"
        else .ok (.self args)
      else .call target <$> compileActuals name args
    | .lambdaApp formals lambdaBody actuals =>
      if !actuals.mentions name then
        return .lambdaBody formals (← compileBody name lambdaBody) actuals
      else if !lambdaBody.mentions name then
        return .lambdaActuals formals lambdaBody (← compileActuals name actuals)
      else .error "self-calls in both lambda body and actuals"
    | _ => .error "unrecognized recursive term"

  def compileActuals (name : String) : Arguments → Except String Actuals
    | .nil => .ok .nil
    | .cons head tail => return .cons (← compileBody name head) (← compileActuals name tail)
end

/-- Check the compiled tree against the original term and the ordered source map.
Admission still checks the actual source proof objects separately. -/
def profile (event : DefineEvent) (body : Body) : Bool :=
  !event.measure.mentions event.name && body.valid event.name &&
  body.term event.name == event.body && body.calls == callMap event.name event.body &&
  !body.calls.isEmpty &&
  body.calls.all (fun call => call.actuals.length == event.formals.length)

def compile (event : DefineEvent) : Except String Body := do
  if event.measure.mentions event.name then throw "self-call in measure"
  let body ← compileBody event.name event.body
  if profile event body then return body
  throw "recursive body failed exact term, call-map, or arity validation"

def measureAt (event : DefineEvent) (prior : Interpretation) (input : List Object) : Object :=
  event.measure.eval prior (bindValues event.formals input)

def decreases (event : DefineEvent) (prior : Interpretation) (child parent : List Object) : Prop :=
  prior "ORD<" [measureAt event prior child, measureAt event prior parent] = .symbol "T"

instance (event : DefineEvent) (prior : Interpretation) (child parent : List Object) :
    Decidable (decreases event prior child parent) := inferInstanceAs (Decidable (_ = _))

/-- The recursive callback makes a subcall only on the recognized well-founded relation.
The demand theorem shows that the fallback branch cannot affect any supported body. -/
def run (event : DefineEvent) (prior : Interpretation) (body : Body)
    (wf : WellFounded (decreases event prior)) (input : List Object) : Object :=
  body.eval prior (bindValues event.formals input) fun child =>
    if _smaller : decreases event prior child input then run event prior body wf child else .nil
termination_by wf.wrap input
decreasing_by exact _smaller

end Silmaril.Milawa.Admission.Recursive
