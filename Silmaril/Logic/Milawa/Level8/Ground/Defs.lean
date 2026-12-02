module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs

/-! Typed GROUND evaluation at the ACL2 8.7 Milawa pin. The evaluator records
the operations it performed without constructing or checking a Level 1 appeal. -/

@[expose] public section

namespace Silmaril.Milawa.Level8.Ground

def initialArities : ArityTable :=
  [("IF", 3), ("EQUAL", 2), ("CONSP", 1), ("CONS", 2), ("CAR", 1), ("CDR", 1),
    ("SYMBOLP", 1), ("SYMBOL-<", 2), ("NATP", 1), ("<", 2), ("+", 2), ("-", 2)]

def definitionGuard (ctx : Context) (d : Definition) : Bool :=
  d.formals.all variableName && decide d.formals.Nodup &&
    d.body.wellFormed ctx.hasArity d.formals.contains &&
    d.equation.wellFormed ctx.hasArity && decide (d.equation ∈ ctx.axioms)

def definitionsGuard (ctx : Context) : Bool :=
  ctx.definitions.all (definitionGuard ctx)

def quotedArgs (values : List Object) : Arguments :=
  .ofList (values.map Term.quote)

def bindValues (formals : List String) (values : List Object) : Substitution :=
  formals.zip (values.map Term.quote)

mutual
  /-- Successful evaluator operations, indexed by the original term and its
  value. In particular, the selected definition carries its live axiom guard. -/
  inductive Evaluation (ctx : Context) : Term → Object → Type where
    | quote (value : Object) : Evaluation ctx (.quote value) value
    | ifNil {test yes no : Term} {value : Object}
        (formed : termAtbl ctx (ifTerm test yes no) = true)
        (condition : Evaluation ctx test .nil) (selected : Evaluation ctx no value) :
        Evaluation ctx (ifTerm test yes no) value
    | ifNonNil {test yes no : Term} {tested value : Object}
        (formed : termAtbl ctx (ifTerm test yes no) = true) (nonNil : tested ≠ .nil)
        (condition : Evaluation ctx test tested) (selected : Evaluation ctx yes value) :
        Evaluation ctx (ifTerm test yes no) value
    | primitive {name : String} {args : Arguments} {values : List Object} {value : Object}
        (formed : termAtbl ctx (.call name args) = true)
        (arguments : EvaluatedArguments ctx args values)
        (computed : Level1.baseEval name values = some value) :
        Evaluation ctx (.call name args) value
    | defined (d : Definition) {args : Arguments} {values : List Object} {value : Object}
        (formed : termAtbl ctx (.call d.name args) = true)
        (live : definitionGuard ctx d = true)
        (arguments : EvaluatedArguments ctx args values)
        (count : d.formals.length = values.length)
        (body : Evaluation ctx (d.body.substitute (bindValues d.formals values)) value) :
        Evaluation ctx (.call d.name args) value
    | lambda (formals : List String) (body : Term) {args : Arguments} {values : List Object}
        {value : Object} (formed : termAtbl ctx (.lambda formals body args) = true)
        (arguments : EvaluatedArguments ctx args values)
        (computed : Evaluation ctx (body.substitute (bindValues formals values)) value) :
        Evaluation ctx (.lambda formals body args) value

  inductive EvaluatedArguments (ctx : Context) : Arguments → List Object → Type where
    | nil : EvaluatedArguments ctx .nil []
    | cons {head : Term} {tail : Arguments} {value : Object} {values : List Object}
        (first : Evaluation ctx head value) (rest : EvaluatedArguments ctx tail values) :
        EvaluatedArguments ctx (.cons head tail) (value :: values)
end

mutual
  def Evaluation.run (ctx : Context) (depth : Nat) (term : Term) :
      Option ((value : Object) × Evaluation ctx term value) :=
    match depth with
    | 0 => none
    | n + 1 =>
      match term with
      | .var _ => none
      | .quote value => some ⟨value, .quote value⟩
      | .call name args =>
        if formed : termAtbl ctx (.call name args) = true then
          match name, args with
          | "IF", .cons test (.cons yes (.cons no .nil)) => do
            let ⟨tested, condition⟩ ← Evaluation.run ctx (n + 1) test
            if isNil : tested = .nil then
              let ⟨value, selected⟩ ← Evaluation.run ctx (n + 1) no
              return ⟨value, .ifNil formed (isNil ▸ condition) selected⟩
            else
              let ⟨value, selected⟩ ← Evaluation.run ctx (n + 1) yes
              return ⟨value, .ifNonNil formed isNil condition selected⟩
          | name, args => do
            let ⟨values, arguments⟩ ← EvaluatedArguments.run ctx (n + 1) args
            match initialArities.lookup name with
            | some arity =>
              if arity == values.length then
                match computed : Level1.baseEval name values with
                | some value => some ⟨value, .primitive formed arguments computed⟩
                | none => none
              else none
            | none =>
              match found : ctx.definitions.find? (fun d => d.name == name) with
              | none => none
              | some d =>
                have same : d.name = name := eq_of_beq
                    (List.find?_some (p := fun entry : Definition => entry.name == name) found)
                if live : definitionGuard ctx d = true then
                  if count : d.formals.length = values.length then do
                    let ⟨value, body⟩ ← Evaluation.run ctx n (d.body.substitute (bindValues d.formals values))
                    return ⟨value, same ▸ Evaluation.defined d (same.symm ▸ formed) live arguments count body⟩
                  else none
                else none
        else none
      | .lambda formals body args =>
        if formed : termAtbl ctx (.lambda formals body args) = true then do
          let ⟨values, arguments⟩ ← EvaluatedArguments.run ctx (n + 1) args
          let ⟨value, computed⟩ ← Evaluation.run ctx n (body.substitute (bindValues formals values))
          return ⟨value, .lambda formals body formed arguments computed⟩
        else none
  termination_by (depth, sizeOf term)
  decreasing_by all_goals (simp_wf; omega)

  def EvaluatedArguments.run (ctx : Context) (depth : Nat) (args : Arguments) :
      Option ((values : List Object) × EvaluatedArguments ctx args values) :=
    match args with
    | .nil => some ⟨[], .nil⟩
    | .cons head tail => do
      let ⟨value, first⟩ ← Evaluation.run ctx depth head
      let ⟨values, rest⟩ ← EvaluatedArguments.run ctx depth tail
      return ⟨value :: values, .cons first rest⟩
  termination_by (depth, sizeOf args)
  decreasing_by all_goals (simp_wf; omega)
end

/-- The initial term must be syntactically ground, including the untaken IF
arm. The lambda body remains scoped to its own formals. -/
def evaluate (ctx : Context) (depth : Nat) (term : Term) :
    Option ((value : Object) × Evaluation ctx term value) :=
  if definitionsGuard ctx && term.wellFormed ctx.hasArity (fun _ => false) then
    Evaluation.run ctx depth term
  else none

def eval (ctx : Context) (depth : Nat) (term : Term) : Option Object :=
  (evaluate ctx depth term).map Sigma.fst

/-- The GROUND tag, natural depth extras and empty subtrace list are typed. -/
structure Step where
  header : TraceHeader
  depth : Nat
  deriving Repr

def resultTerm (iffp : Bool) (value : Object) : Term :=
  if iffp && value != .nil then truthTerm else .quote value

/-- The output of the recognizer carries the exact source RHS comparison. -/
structure Step.Result (ctx : Context) (step : Step) where
  value : Object
  evaluated : Evaluation ctx step.header.lhs value
  formed : step.header.atbl ctx = true
  resultEq : step.header.rhs = resultTerm step.header.iffp value

def Step.evaluate (step : Step) (ctx : Context) : Option (step.Result ctx) := do
  if formed : step.header.atbl ctx = true then
    let ⟨value, evaluated⟩ ← Ground.evaluate ctx step.depth step.header.lhs
    if resultEq : step.header.rhs = resultTerm step.header.iffp value then
      return ⟨value, evaluated, formed, resultEq⟩
    else none
  else none

def Step.sourceGuard (step : Step) (ctx : Context) : Bool :=
  (step.evaluate ctx).isSome

def ifWhenNil : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (literal x) (.pequal (ifTerm x y z) z)

def ifWhenNonNil : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (.pequal x nilTerm) (.pequal (ifTerm x y z) y)

def iffTWhenNonNil : Formula :=
  let x := Term.var "X"
  .por (.pequal x nilTerm) (relation true x truthTerm)

def substituteIntoNotPequal : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (.pequal x y) (.por (.pnot (.pequal z x)) (.pnot (.pequal z y)))

/-- Exact formulas used by the Level 1 construction. The recipe checks these
up front, even when a particular input needs only a subset. -/
structure ProofFacts (ctx : Context) : Prop where
  equalArity : ctx.hasArity "EQUAL" 2 = true
  iffArity : ctx.hasArity "IFF" 2 = true
  ifArity : ctx.hasArity "IF" 3 = true
  reflexivity : pequalReflexivity ∈ ctx.axioms
  symmetry : pequalCommutativity ∈ ctx.theorems
  transitivity : transitivityOfPequal ∈ ctx.theorems
  equalWhenSame : equalWhenSame ∈ ctx.axioms
  iffFromPequal : iffFromPequal ∈ ctx.theorems
  notTOrNotNil : Inference.notTOrNotNil ∈ ctx.theorems
  substituteIntoNotPequal : substituteIntoNotPequal ∈ ctx.theorems
  ifWhenNil : ifWhenNil ∈ ctx.axioms
  ifWhenNonNil : ifWhenNonNil ∈ ctx.axioms
  iffTWhenNonNil : iffTWhenNonNil ∈ ctx.theorems

def proofFactsGuard (ctx : Context) : Bool :=
  ctx.hasArity "EQUAL" 2 && ctx.hasArity "IFF" 2 && ctx.hasArity "IF" 3 &&
    decide (pequalReflexivity ∈ ctx.axioms) &&
    decide (pequalCommutativity ∈ ctx.theorems) &&
    decide (transitivityOfPequal ∈ ctx.theorems) &&
    decide (equalWhenSame ∈ ctx.axioms) &&
    decide (iffFromPequal ∈ ctx.theorems) &&
    decide (Inference.notTOrNotNil ∈ ctx.theorems) &&
    decide (substituteIntoNotPequal ∈ ctx.theorems) &&
    decide (ifWhenNil ∈ ctx.axioms) && decide (ifWhenNonNil ∈ ctx.axioms) &&
    decide (iffTWhenNonNil ∈ ctx.theorems)

def level : Level Step where
  check ctx step :=
    if proofFactsGuard ctx && step.sourceGuard ctx then some step.header.formula else none

end Silmaril.Milawa.Level8.Ground
