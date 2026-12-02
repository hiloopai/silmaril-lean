module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
public import Silmaril.Logic.Milawa.Level8.Ground.Evaluator.Defs

/-! Typed projection of Milawa's syntax restriction evaluator at the ACL2 8.7 pin.
Source functions and arithmetic boundaries are listed in the live rewrite guide. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Syntax

open Level8.EqTrace (termObject objectSize objectCompare)

def quoteRange (sigma : Substitution) : Substitution :=
  sigma.map fun (name, term) => (name, .quote (termObject term))

mutual
  def termVarsAux (term : Term) (acc : List String) : List String :=
    match term with
    | .var name => name :: acc
    | .quote _ => acc
    | .call _ args | .lambda _ _ args => argsVarsAux args acc

  def argsVarsAux (args : Arguments) (acc : List String) : List String :=
    match args with
    | .nil => acc
    | .cons term rest => termVarsAux term (argsVarsAux rest acc)
end

/-- LOGIC.TERM-VARS preserves repeated occurrences and visits only actuals
of a lambda. Its body is scoped to the formals. -/
def termVars (term : Term) : List String := termVarsAux term []

/-- FAST-DIFFERENCE$ reverses the missing variables; the grounding
accumulator reverses them again as it prepends their quoted bindings. -/
def extendGroundingSigma (term : Term) (sigma : Substitution) : Substitution :=
  let missing := (termVars term).filter (fun name => (sigma.lookup name).isNone)
  missing.map (fun name => (name, .quote (.symbol name))) ++ sigma

def constantValue : Object → Option Object
  | .cons (.symbol "QUOTE") (.cons value (.symbol "NIL")) => some value
  | _ => none

mutual
  /-- LOGIC.TERM-< is called on unquoted data. Its logical count recurrence
  also covers objects assembled by syntax primitives such as CONS. -/
  def objectTermCounts (obj : Object) : Nat × Nat × Nat :=
    match constantValue obj with
    | some value => (0, 0, objectSize value)
    | none =>
      match obj with
      | .symbol name => (if variableName name then 1 else 0, 0, 0)
      | .cons head tail =>
        if head.isCons || (head.isSymbol && functionName head.symbolName) then
          let (vars, calls, constants) := objectTermListCounts tail
          (vars, calls + 1, constants)
        else (0, 0, 0)
      | .nat _ => (0, 0, 0)

  def objectTermListCounts : Object → Nat × Nat × Nat
    | .cons head tail =>
      let (vars, calls, constants) := objectTermCounts head
      let (restVars, restCalls, restConstants) := objectTermListCounts tail
      (vars + restVars, calls + restCalls, constants + restConstants)
    | _ => (0, 0, 0)
end

def termOrder (left right : Object) : Option Object := do
  let (lv, lf, lc) := objectTermCounts left
  let (rv, rf, rc) := objectTermCounts right
  if ![lv, lf, lc, rv, rf, rc].all (· < 1073741824) then none else
  let order := (compare lv rv).then
    ((compare lf rf).then ((compare lc rc).then (objectCompare left right)))
  return Object.bool (order == .lt)

def arities : ArityTable :=
  ("LOGIC.TERM-<", 2) :: ("LOGIC.CONSTANTP", 1) :: Level8.Ground.initialArities

def primitive : String → List Object → Option Object
  | "LOGIC.TERM-<", [left, right] => termOrder left right
  | "LOGIC.CONSTANTP", [value] => some (Object.bool (constantValue value).isSome)
  | name, values => Level1.baseEval name values

/-- The outer option fails closed on a source runtime error. The inner
option distinguishes evaluator failure from a successful quoted value. -/
abbrev Evaluation := Option (Option Object)

mutual
  def evaluate (defs : List Definition) (depth : Nat) (term : Term) : Evaluation := do
    if _h : depth = 0 then return none
    match term with
    | .quote value => return some value
    | .var _ => return none
    | .call "IF" (.cons test (.cons yes (.cons no .nil))) =>
      match ← evaluate defs depth test with
      | none => return none
      | some value => if value == .nil then evaluate defs depth no else evaluate defs depth yes
    | .call name args =>
      let some values ← evaluateArgs defs depth args | return none
      match arities.lookup name with
      | some arity =>
        if arity == values.length then some <$> primitive name values else return none
      | none =>
        let some defn := defs.find? (fun entry => entry.name == name) | return none
        if defn.formals.length == values.length then
          evaluate defs (depth - 1) (defn.body.substitute (Level8.Ground.bindValues defn.formals values))
        else return none
    | .lambda formals body args =>
      let some values ← evaluateArgs defs depth args | return none
      evaluate defs (depth - 1) (body.substitute (Level8.Ground.bindValues formals values))
  termination_by (depth, sizeOf term)
  decreasing_by all_goals (simp_wf; omega)

  def evaluateArgs (defs : List Definition) (depth : Nat) (args : Arguments) :
      Option (Option (List Object)) := do
    match args with
    | .nil => return some []
    | .cons term rest =>
      let value ← evaluate defs depth term
      let values ← evaluateArgs defs depth rest
      return List.cons <$> value <*> values
  termination_by (depth, sizeOf args)
  decreasing_by all_goals (simp_wf; omega)
end

inductive Decision where
  | passed | falseValue | evaluationFailed
  deriving DecidableEq, Repr

/-- Each restriction extends the same quoted match, and the first ordinary
failure stops evaluation of the remaining restrictions. -/
def checkRestrictions (defs : List Definition) (depth : Nat) (quoted : Substitution) :
    List Term → Option Decision
  | [] => some .passed
  | restriction :: rest => do
    let target := restriction.substitute (extendGroundingSigma restriction quoted)
    match ← evaluate defs depth target with
    | none => return .evaluationFailed
    | some value =>
      if value == .nil then return .falseValue else checkRestrictions defs depth quoted rest

end Silmaril.Milawa.ClauseRewrite.Live.Syntax
