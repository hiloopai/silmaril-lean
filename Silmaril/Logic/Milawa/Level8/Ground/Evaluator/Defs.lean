module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! Typed GROUND evaluation at the ACL2 8.7 Milawa pin. The evaluator records
the operations it performed without constructing or checking a Level 1 appeal. -/

@[expose] public section

namespace Silmaril.Milawa.Level8.Ground

def termAtArity (ctx : Context) (term : Term) : Bool :=
  term.wellFormed ctx.hasArity (fun _ => true)

def ifApplication (test yes no : Term) : Term :=
  .call "IF" (.cons test (.cons yes (.cons no .nil)))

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
        (formed : termAtArity ctx (ifApplication test yes no) = true)
        (condition : Evaluation ctx test .nil) (selected : Evaluation ctx no value) :
        Evaluation ctx (ifApplication test yes no) value
    | ifNonNil {test yes no : Term} {tested value : Object}
        (formed : termAtArity ctx (ifApplication test yes no) = true) (nonNil : tested ≠ .nil)
        (condition : Evaluation ctx test tested) (selected : Evaluation ctx yes value) :
        Evaluation ctx (ifApplication test yes no) value
    | primitive {name : String} {args : Arguments} {values : List Object} {value : Object}
        (formed : termAtArity ctx (.call name args) = true)
        (arguments : EvaluatedArguments ctx args values)
        (computed : Level1.baseEval name values = some value) :
        Evaluation ctx (.call name args) value
    | defined (d : Definition) {args : Arguments} {values : List Object} {value : Object}
        (formed : termAtArity ctx (.call d.name args) = true)
        (live : definitionGuard ctx d = true)
        (arguments : EvaluatedArguments ctx args values)
        (count : d.formals.length = values.length)
        (body : Evaluation ctx (d.body.substitute (bindValues d.formals values)) value) :
        Evaluation ctx (.call d.name args) value
    | lambda (formals : List String) (body : Term) {args : Arguments} {values : List Object}
        {value : Object} (formed : termAtArity ctx (.lambda formals body args) = true)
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
        if formed : termAtArity ctx (.call name args) = true then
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
        if formed : termAtArity ctx (.lambda formals body args) = true then do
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

def resultTerm (iffp : Bool) (value : Object) : Term :=
  if iffp && value != .nil then .quote .truth else .quote value

/-- A successful source comparison of the evaluated term and the trace RHS. -/
structure Recognized (ctx : Context) (lhs rhs : Term) (iffp : Bool) where
  value : Object
  evaluated : Evaluation ctx lhs value
  resultEq : rhs = resultTerm iffp value

def recognize (ctx : Context) (depth : Nat) (lhs rhs : Term) (iffp : Bool) :
    Option (Recognized ctx lhs rhs iffp) := do
  let ⟨value, evaluated⟩ ← evaluate ctx depth lhs
  if resultEq : rhs = resultTerm iffp value then
    return ⟨value, evaluated, resultEq⟩
  else none

/-- The local GROUND field check, independent of the recursive trace type. -/
def recognizes (ctx : Context) (depth : Nat) (lhs rhs : Term) (iffp : Bool) : Bool :=
  (recognize ctx depth lhs rhs iffp).isSome

end Silmaril.Milawa.Level8.Ground
