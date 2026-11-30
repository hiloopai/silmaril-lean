module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs

@[expose] public section

namespace Silmaril.Milawa.Admission.Recursive

mutual
  /-- An evaluation plan retaining the original Milawa term, including conditional
  tests and applied lambda bindings. -/
  inductive Body where
    | stable (term : Term)
    | self (args : Actuals)
    | branch (test yes no : Body)
    | call (target : String) (args : Actuals)
    | lambdaApp (formals : List String) (body : Body) (actuals : Actuals)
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
    | .self args => .call name (args.terms name)
    | .branch test yes no => .call "IF" (.ofList [test.term name, yes.term name, no.term name])
    | .call target args => .call target (args.terms name)
    | .lambdaApp formals body actuals => .lambdaApp formals (body.term name) (actuals.terms name)

  def Actuals.terms (name : String) : Actuals → Arguments
    | .nil => .nil
    | .cons head tail => .cons (head.term name) (tail.terms name)
end

mutual
  def Body.calls (name : String) : Body → List RecursiveCall
    | .stable _ => []
    | .self args => ⟨(args.terms name).toList, []⟩ :: args.calls name
    | .branch test yes no => test.calls name ++
      (addRuler (test.term name) (yes.calls name) ++ addRuler (negate (test.term name)) (no.calls name))
    | .call _ args => args.calls name
    | .lambdaApp formals body actuals =>
      actuals.calls name ++
        (body.calls name).map (RecursiveCall.substitute (formals.zip (actuals.terms name).toList))

  def Actuals.calls (name : String) : Actuals → List RecursiveCall
    | .nil => []
    | .cons head tail => head.calls name ++ tail.calls name
end

/-- All actuals and rulers use only the enclosing lambda's formals. -/
def callClosedOver (formals : List String) (call : RecursiveCall) : Bool :=
  call.actuals.all (closedOver formals) && call.rulers.all (closedOver formals)

mutual
  def Body.valid (name : String) : Body → Bool
    | .stable term => !term.mentions name
    | .self args => args.valid name
    | .branch test yes no => name != "IF" && test.valid name && yes.valid name && no.valid name
    | .call target args => target != name && args.valid name
    | .lambdaApp formals body actuals =>
      lambdaBinderValid formals (body.term name) (actuals.terms name) &&
        actuals.valid name && body.valid name && (body.calls name).all (callClosedOver formals)

  def Actuals.valid (name : String) : Actuals → Bool
    | .nil => true
    | .cons head tail => head.valid name && tail.valid name
end

mutual
  /-- The calls demanded under the supplied interpretation, listed in source map
  order. A self-call entry precedes its argument entries in this order. Its actuals
  are evaluated before the self-call by the executable evaluator. -/
  def Body.demanded (name : String) (interpret : Interpretation) (env : Valuation) :
      Body → List RecursiveCall
    | .stable _ => []
    | .self args => ⟨(args.terms name).toList, []⟩ :: args.demanded name interpret env
    | .branch test yes no =>
      let testTerm := test.term name
      test.demanded name interpret env ++
        if testTerm.eval interpret env = .nil then
          addRuler (negate testTerm) (no.demanded name interpret env)
        else addRuler testTerm (yes.demanded name interpret env)
    | .call _ args => args.demanded name interpret env
    | .lambdaApp formals body actuals =>
      let terms := actuals.terms name
      let localEnv := bindValues formals (Term.evalArgs interpret env terms)
      actuals.demanded name interpret env ++
        (body.demanded name interpret localEnv).map (RecursiveCall.substitute (formals.zip terms.toList))

  def Actuals.demanded (name : String) (interpret : Interpretation) (env : Valuation) :
      Actuals → List RecursiveCall
    | .nil => []
    | .cons head tail => head.demanded name interpret env ++ tail.demanded name interpret env
end

mutual
  /-- Select exactly one IF branch. Ordinary and recursive application arguments
  are evaluated before the operation is called. -/
  def Body.eval (prior : Interpretation) (env : Valuation) (self : List Object → Object) :
      Body → Object
    | .stable term => term.eval prior env
    | .self args => self (args.eval prior env self)
    | .branch test yes no =>
      if test.eval prior env self = .nil then no.eval prior env self else yes.eval prior env self
    | .call target args => prior target (args.eval prior env self)
    | .lambdaApp formals body actuals =>
      body.eval prior (bindValues formals (actuals.eval prior env self)) self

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
      return .branch (← compileBody name test) (← compileBody name yes) (← compileBody name no)
    | .call target args => do
      let compiled ← compileActuals name args
      return if target = name then .self compiled else .call target compiled
    | .lambdaApp formals lambdaBody actuals =>
      return .lambdaApp formals (← compileBody name lambdaBody) (← compileActuals name actuals)
    | _ => .error "unrecognized recursive term"

  def compileActuals (name : String) : Arguments → Except String Actuals
    | .nil => .ok .nil
    | .cons head tail => return .cons (← compileBody name head) (← compileActuals name tail)
end

/-- Check the compiled tree against the original term and the ordered source map.
Admission still checks the actual source proof objects separately. -/
def profile (event : DefineEvent) (body : Body) : Bool :=
  !event.measure.mentions event.name && body.valid event.name &&
  body.term event.name == event.body && body.calls event.name == callMap event.name event.body &&
  !(body.calls event.name).isEmpty &&
  (body.calls event.name).all (fun call => call.actuals.length == event.formals.length)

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
  body.eval prior (bindValues event.formals input) (event.assign (fun child =>
    if _smaller : decreases event prior child input then run event prior body wf child else .nil) prior event.name)
termination_by wf.wrap input
decreasing_by exact _smaller

end Silmaril.Milawa.Admission.Recursive
