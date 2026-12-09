module

/-! The abstract interface for Milawa checkers over typed appeals and explicit contexts. -/

@[expose] public section

namespace Silmaril.Milawa

universe u v w

/-- The Milawa object domain. Symbols are identified by their names. -/
inductive Object where
  | symbol (name : String)
  | nat (value : Nat)
  | cons (head tail : Object)
  deriving DecidableEq, Repr

def Object.nil : Object := .symbol "NIL"

def Object.truth : Object := .symbol "T"

def variableName (name : String) : Bool :=
  name != "NIL" && name != "T"

def functionName (name : String) : Bool :=
  !["NIL", "QUOTE", "PEQUAL*", "PNOT*", "POR*", "FIRST", "SECOND", "THIRD", "FOURTH", "FIFTH",
    "AND", "OR", "LIST", "COND", "LET", "LET*"].contains name

mutual
  /-- An applied lambda has a body closed over its formals and caller-scoped actuals. -/
  inductive Term where
    | var (name : String)
    | quote (value : Object)
    | call (name : String) (args : Arguments)
    | lambda (formals : List String) (body : Term) (actuals : Arguments)
    deriving DecidableEq, Repr

  inductive Arguments where
    | nil
    | cons (head : Term) (tail : Arguments)
    deriving DecidableEq, Repr
end

def Arguments.ofList : List Term → Arguments
  | [] => .nil
  | head :: tail => .cons head (ofList tail)

def Arguments.toList : Arguments → List Term
  | .nil => []
  | .cons head tail => head :: tail.toList

def Arguments.length : Arguments → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

def Arguments.quoted : Arguments → Option (List Object)
  | .nil => some []
  | .cons (.quote value) tail => (value :: ·) <$> tail.quoted
  | .cons _ _ => none

inductive Formula where
  | pequal (lhs rhs : Term)
  | pnot (arg : Formula)
  | por (lhs rhs : Formula)
  deriving DecidableEq, Repr

abbrev ArityTable := List (String × Nat)
abbrev Substitution := List (String × Term)
abbrev Interpretation := String → List Object → Object
abbrev Valuation := String → Object

mutual
  /-- Simultaneous first-match substitution. Lambda formals bind only in the body. -/
  def Term.substitute (sigma : Substitution) : Term → Term
    | .var name => (sigma.lookup name).getD (.var name)
    | .quote value => .quote value
    | .call name args => .call name (args.substitute sigma)
    | .lambda formals body actuals => .lambda formals body (actuals.substitute sigma)

  def Arguments.substitute (sigma : Substitution) : Arguments → Arguments
    | .nil => .nil
    | .cons head tail => .cons (head.substitute sigma) (tail.substitute sigma)
end

def Formula.substitute (sigma : Substitution) : Formula → Formula
  | .pequal lhs rhs => .pequal (lhs.substitute sigma) (rhs.substitute sigma)
  | .pnot arg => .pnot (arg.substitute sigma)
  | .por lhs rhs => .por (lhs.substitute sigma) (rhs.substitute sigma)

mutual
  /-- The supplied predicate checks variable scope. The arity predicate may be
  universally true when only term syntax is being checked. -/
  def Term.wellFormed (arity : String → Nat → Bool) (scope : String → Bool) : Term → Bool
    | .var name => variableName name && scope name
    | .quote _ => true
    | .call name args =>
      functionName name && arity name args.length && args.wellFormed arity scope
    | .lambda formals body actuals =>
      formals.all variableName && decide formals.Nodup && (formals.length == actuals.length) &&
        body.wellFormed arity formals.contains && actuals.wellFormed arity scope

  def Arguments.wellFormed (arity : String → Nat → Bool) (scope : String → Bool) : Arguments → Bool
    | .nil => true
    | .cons head tail => head.wellFormed arity scope && tail.wellFormed arity scope
end

def Term.syntaxOk (term : Term) : Bool :=
  term.wellFormed (fun _ _ => true) (fun _ => true)

def Formula.wellFormed (arity : String → Nat → Bool) : Formula → Bool
  | .pequal lhs rhs => lhs.wellFormed arity (fun _ => true) && rhs.wellFormed arity (fun _ => true)
  | .pnot arg => arg.wellFormed arity
  | .por lhs rhs => lhs.wellFormed arity && rhs.wellFormed arity

def Formula.syntaxOk (f : Formula) : Bool :=
  f.wellFormed (fun _ _ => true)

def substitutionOk (sigma : Substitution) : Bool :=
  sigma.all (fun (name, term) => variableName name && term.syntaxOk)

mutual
  def Term.eval (interpret : Interpretation) (env : Valuation) : Term → Object
    | .var name => env name
    | .quote value => value
    | .call name args => interpret name (args.eval interpret env)
    | .lambda formals body actuals =>
      let bindings := formals.zip (actuals.eval interpret env)
      body.eval interpret (fun name => (bindings.lookup name).getD .nil)

  def Arguments.eval (interpret : Interpretation) (env : Valuation) : Arguments → List Object
    | .nil => []
    | .cons head tail => head.eval interpret env :: tail.eval interpret env
end

def Formula.holds (interpret : Interpretation) (env : Valuation) : Formula → Prop
  | .pequal lhs rhs => lhs.eval interpret env = rhs.eval interpret env
  | .pnot arg => ¬arg.holds interpret env
  | .por lhs rhs => lhs.holds interpret env ∨ rhs.holds interpret env

def Formula.Valid (interpret : Interpretation) (f : Formula) : Prop :=
  ∀ env, f.holds interpret env

/-- A registered definition contributes its universally quantified equation to
the model obligations. The checker receives the axiom table explicitly. -/
structure Definition where
  name : String
  formals : List String
  body : Term

def Definition.equation (d : Definition) : Formula :=
  .pequal (.call d.name (Arguments.ofList (d.formals.map Term.var))) d.body

structure Context where
  arities : ArityTable := []
  definitions : List Definition := []
  axioms : List Formula := []
  theorems : List Formula := []

def Context.hasArity (ctx : Context) (name : String) (count : Nat) : Bool :=
  ctx.arities.lookup name == some count

/-- Previously proved theorems are hypotheses of contextual satisfaction. -/
structure Context.Satisfies (ctx : Context) (interpret : Interpretation) : Prop where
  definitions : ∀ d ∈ ctx.definitions, d.equation.Valid interpret
  axioms : ∀ f ∈ ctx.axioms, f.Valid interpret
  theorems : ∀ f ∈ ctx.theorems, f.Valid interpret

/-- The input representation can vary by checker level. A successful check
returns the formula it checked in the supplied context. -/
structure Level (Input : Type u) where
  check : Context → Input → Option Formula

def Level.Accepts {Input : Type u} (level : Level Input)
    (ctx : Context) (input : Input) (conclusion : Formula) : Prop :=
  level.check ctx input = some conclusion

/-- A reduction supplies a lower-level input with the same checked conclusion
in the same context for every successful upper-level check. -/
structure Level.Refines {Input : Type u} {LowerInput : Type v} (upper : Level Input) (lower : Level LowerInput) where
  reduce : Context → Input → Option LowerInput
  preserves : ∀ {ctx input conclusion}, upper.Accepts ctx input conclusion →
    ∃ witness, reduce ctx input = some witness ∧ lower.Accepts ctx witness conclusion

/-- Compose reductions without changing the context or checked conclusion. -/
def Level.Refines.trans {Input : Type u} {Mid : Type v} {Lower : Type w}
    {upper : Level Input} {mid : Level Mid} {lower : Level Lower}
    (first : upper.Refines mid) (second : mid.Refines lower) : upper.Refines lower := by
  refine ⟨fun ctx input => Option.bind (first.reduce ctx input) (second.reduce ctx), ?_⟩
  intro ctx input conclusion accepted
  obtain ⟨m, firstEq, midAccepted⟩ := first.preserves accepted
  obtain ⟨l, secondEq, lowerAccepted⟩ := second.preserves midAccepted
  exact ⟨l, by simpa [firstEq] using secondEq, lowerAccepted⟩

end Silmaril.Milawa
