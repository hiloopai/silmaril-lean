module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! Typed world, rule and theory predicates from ACL2 8.7. Source contracts
are recorded in `docs/projects/logic/milawa-world.md`. -/

@[expose] public section

namespace Silmaril.Milawa

inductive ForceMode where
  | never | weak | strong
  deriving DecidableEq, Repr

structure Hypothesis where
  term : Term
  forceMode : ForceMode
  limitp : Bool
  limit : Nat
  deriving DecidableEq, Repr

structure Rule where
  name : String
  kind : String
  hyps : List Hypothesis
  equiv : String
  lhs : Term
  rhs : Term
  restrictions : List Term
  criticalHyps : List Term
  deriving DecidableEq, Repr

/-- The non-typed fields of RW.RULEP and RW.HYPP. Symbol names, proper
lists, the force mode and numeric limits are represented by their types. -/
def Rule.shapeOk (rule : Rule) : Bool :=
  functionName rule.equiv && rule.lhs.syntaxOk && rule.rhs.syntaxOk &&
    rule.hyps.all (fun hyp => hyp.term.syntaxOk) &&
    rule.restrictions.all Term.syntaxOk && rule.criticalHyps.all Term.syntaxOk

/-- RW.RULE-ATBLP checks hypothesis terms and critical hypotheses.
Syntax restrictions are inspected only by the source rule application. -/
def Rule.arityOk (ctx : Context) (rule : Rule) : Bool :=
  let termAt := fun t : Term => t.wellFormed ctx.hasArity (fun _ => true)
  ctx.hasArity rule.equiv 2 && termAt rule.lhs && termAt rule.rhs &&
    rule.hyps.all (fun hyp => termAt hyp.term) && rule.criticalHyps.all termAt

def Rule.formula (rule : Rule) : Formula :=
  let literal := fun (term : Term) => Formula.pnot (.pequal term (.quote .nil))
  let result := literal (.call rule.equiv (.cons rule.lhs (.cons rule.rhs .nil)))
  rule.hyps.foldr (fun hyp tail => .por (literal (.call "NOT" (.cons hyp.term .nil))) tail) result

def Rule.envOk (ctx : Context) (rule : Rule) : Bool :=
  ctx.theorems.contains rule.formula

/-- RW.LEADING-SYMBOL on well-formed terms. Variables, quoted objects and
applied lambdas use the NIL bucket. -/
def Rule.leadingSymbol (rule : Rule) : String :=
  match rule.lhs with
  | .call name _ => name
  | _ => "NIL"

/-- A theory tree retains the source's bucket and branch structure. Its shape
check tests each bucket's rules against the node's leading symbol. -/
inductive Theory where
  | empty
  | node (leading : String) (left right : Theory) (buckets : List (String × List Rule))
  deriving Repr

def Theory.shapeOk : Theory → Bool
  | .empty => true
  | .node leading left right buckets =>
      buckets.all (fun (_, rules) =>
        rules.all (fun rule => rule.shapeOk && rule.leadingSymbol == leading)) &&
      left.shapeOk && right.shapeOk

def Theory.allRules (p : Rule → Bool) : Theory → Bool
  | .empty => true
  | .node _ left right buckets =>
      buckets.all (fun (_, rules) => rules.all p) && left.allRules p && right.allRules p

/-- A world supplied to the checker. The theory table keeps its source order. -/
structure World where
  index : Nat
  forcingp : Bool := false
  betamode : String := "NIL"
  liftlimit : Nat := 0
  splitlimit : Nat := 0
  blimit : Nat := 0
  rlimit : Nat := 0
  rwn : Nat := 0
  urwn : Nat := 0
  noexec : List String := []
  theories : List (String × Theory) := []
  defs : List Definition := []
  depth : Nat := 0
  allrules : List Rule := []
  assmPrimaryp : Bool := false
  assmSecondaryp : Bool := false
  assmDirectp : Bool := false
  assmNegativep : Bool := false

/-- DEFINITIONP on a typed defining equation. The RHS can use only its
formals at the outer scope. Applied lambda bodies check their own scopes. -/
def Definition.shapeOk (definition : Definition) : Bool :=
  functionName definition.name && definition.formals.all variableName &&
    decide definition.formals.Nodup &&
    definition.body.wellFormed (fun _ _ => true) definition.formals.contains

/-- TACTIC.WORLDP on typed fields. -/
def World.shapeOk (world : World) : Bool :=
  world.noexec.all functionName &&
    world.theories.all (fun (_, theory) => theory.shapeOk) &&
    world.defs.all Definition.shapeOk &&
    world.allrules.all Rule.shapeOk

/-- TACTIC.WORLD-ATBLP, on worlds satisfying the shape predicate. -/
def World.arityOk (ctx : Context) (world : World) : Bool :=
  world.theories.all (fun (_, theory) => theory.allRules (Rule.arityOk ctx)) &&
    world.allrules.all (Rule.arityOk ctx) &&
    world.defs.all (fun d => d.equation.wellFormed ctx.hasArity)

/-- TACTIC.WORLD-ENV-OKP, on worlds satisfying the shape predicate. -/
def World.envOk (ctx : Context) (world : World) : Bool :=
  world.theories.all (fun (_, theory) => theory.allRules (Rule.envOk ctx)) &&
    world.allrules.all (Rule.envOk ctx) &&
    world.defs.all (fun d => ctx.axioms.contains d.equation)

def World.valid (ctx : Context) (world : World) : Bool :=
  world.shapeOk && world.arityOk ctx && world.envOk ctx

def worldsOk (ctx : Context) (worlds : List World) : Bool :=
  worlds.all (World.valid ctx)

/-- TACTIC.FIND-WORLD selects the first matching index. -/
def World.find (index : Nat) (worlds : List World) : Option World :=
  worlds.find? (fun world => world.index == index)

/-- Check the supplied world table in the live context before lookup. -/
def World.resolve (ctx : Context) (index : Nat) (worlds : List World) : Option World :=
  if worldsOk ctx worlds then World.find index worlds else none

/-- The cdr of a missing source theory lookup is NIL. -/
def World.theory (world : World) (name : String) : Theory :=
  (world.theories.lookup name).getD .empty

end Silmaril.Milawa
