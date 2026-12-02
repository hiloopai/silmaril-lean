module

public import Silmaril.Logic.Milawa.Level1.Defs

/-! The typed `TACTIC.COMPILE-SKELETON` slice. Source guards and witness
coverage are recorded separately in `docs/projects/milawa-level11.md`. -/

@[expose] public section

namespace Silmaril.Milawa.Level11

abbrev Clause := List Term
abbrev Goals := List Clause

def literal (term : Term) : Formula := .pnot (.pequal term (.quote .nil))

def clauseFormula : Clause → Option Formula
  | [] => none
  | head :: tail => some (Level1.disjoin (literal head) (tail.map literal))

def goalFormulas (goals : Goals) : Option (List Formula) :=
  goals.mapM clauseFormula

def termAt (ctx : Context) (term : Term) : Bool :=
  term.wellFormed ctx.hasArity (fun _ => true)

def unary (name : String) (arg : Term) : Term :=
  .call name (.cons arg .nil)

mutual
  /-- Replacement visits the entire term and the actuals of a lambda, leaving its body scoped. -/
  def replaceTerm (expr replacement : Term) (term : Term) : Term :=
    if term = expr then replacement else
      match term with
      | .call fn args => .call fn (replaceArgs expr replacement args)
      | .lambda formals body actuals => .lambda formals body (replaceArgs expr replacement actuals)
      | .var _ | .quote _ => term

  def replaceArgs (expr replacement : Term) : Arguments → Arguments
    | .nil => .nil
    | .cons arg rest =>
        .cons (replaceTerm expr replacement arg) (replaceArgs expr replacement rest)
end

mutual
  def occursFree (name : String) : Term → Bool
    | .var v => v == name
    | .quote _ => false
    | .call _ args | .lambda _ _ args => occursFreeInArgs name args

  def occursFreeInArgs (name : String) : Arguments → Bool
    | .nil => false
    | .cons term tail => occursFree name term || occursFreeInArgs name tail
end

inductive ForceMode where
  | never | weak | strong

structure Hypothesis where
  term : Term
  forceMode : ForceMode
  limitp : Bool
  limit : Nat

structure Rule where
  name : String
  kind : String
  hyps : List Hypothesis
  equiv : String
  lhs : Term
  rhs : Term
  restrictions : List Term
  criticalHyps : List Term

def Rule.shapeOk (rule : Rule) : Bool :=
  functionName rule.equiv && rule.lhs.syntaxOk && rule.rhs.syntaxOk &&
    rule.hyps.all (fun hyp => hyp.term.syntaxOk) &&
    rule.restrictions.all Term.syntaxOk && rule.criticalHyps.all Term.syntaxOk

def Rule.arityOk (ctx : Context) (rule : Rule) : Bool :=
  ctx.hasArity rule.equiv 2 && termAt ctx rule.lhs && termAt ctx rule.rhs &&
    rule.hyps.all (fun hyp => termAt ctx hyp.term) && rule.criticalHyps.all (termAt ctx)

def Rule.formula (rule : Rule) : Formula :=
  let result := literal (.call rule.equiv (.cons rule.lhs (.cons rule.rhs .nil)))
  rule.hyps.foldr (fun hyp tail => .por (literal (unary "NOT" hyp.term)) tail) result

def Rule.envOk (ctx : Context) (rule : Rule) : Bool :=
  ctx.theorems.contains rule.formula

def Rule.leadingSymbol (rule : Rule) : String :=
  match rule.lhs with
  | .call name _ => name
  | _ => "NIL"

/-- A theory tree retains the source's bucket and branch structure. Its shape
check tests each bucket's rules against the node's leading symbol. -/
inductive Theory where
  | empty
  | node (leading : String) (left right : Theory) (buckets : List (String × List Rule))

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
  forcingp : Bool
  betamode : String
  liftlimit : Nat
  splitlimit : Nat
  blimit : Nat
  rlimit : Nat
  rwn : Nat
  urwn : Nat
  noexec : List String
  theories : List (String × Theory)
  defs : List Definition
  depth : Nat
  allrules : List Rule
  assmPrimaryp : Bool
  assmSecondaryp : Bool
  assmDirectp : Bool
  assmNegativep : Bool

def World.shapeOk (world : World) : Bool :=
  world.noexec.all functionName &&
    world.theories.all (fun (_, theory) => theory.shapeOk) &&
    world.defs.all (fun d =>
      functionName d.name && d.formals.all variableName && decide d.formals.Nodup &&
        d.body.wellFormed (fun _ _ => true) d.formals.contains) &&
    world.allrules.all Rule.shapeOk

def World.arityOk (ctx : Context) (world : World) : Bool :=
  world.theories.all (fun (_, theory) => theory.allRules (Rule.arityOk ctx)) &&
    world.allrules.all (Rule.arityOk ctx) &&
    world.defs.all (fun d => d.equation.wellFormed ctx.hasArity)

def World.envOk (ctx : Context) (world : World) : Bool :=
  world.theories.all (fun (_, theory) => theory.allRules (Rule.envOk ctx)) &&
    world.allrules.all (Rule.envOk ctx) &&
    world.defs.all (fun d => ctx.axioms.contains d.equation)

def worldsOk (ctx : Context) (worlds : List World) : Bool :=
  worlds.all (fun world => world.shapeOk && world.arityOk ctx && world.envOk ctx)

def findWorld (index : Nat) (worlds : List World) : Option World :=
  worlds.find? (fun world => world.index == index)

/-- Normalize the outer chain of negative literals, tracking parity as the
source removes pairs of negations. -/
def normalizeNots (negated : Bool) (term : Term) : Term :=
  let finish := if negated then unary "NOT" term else term
  match term with
  | .call "NOT" (.cons arg .nil) => normalizeNots (!negated) arg
  | .call "IF" (.cons arg (.cons (.quote (.symbol "NIL")) (.cons (.quote (.symbol "T")) .nil))) =>
      normalizeNots (!negated) arg
  | .call "EQUAL" (.cons lhs (.cons rhs .nil)) | .call "IFF" (.cons lhs (.cons rhs .nil)) =>
      if lhs == .quote .nil then normalizeNots (!negated) rhs
      else if rhs == .quote .nil then normalizeNots (!negated) lhs
      else finish
  | _ => finish
termination_by structural term

def simpleNegativeGuts : Term → Option Term
  | .call "NOT" (.cons arg .nil) => some arg
  | _ => none

def obvious (term : Term) : Bool :=
  match simpleNegativeGuts term with
  | some arg => arg == .quote .nil
  | none => match term with
    | .quote value => value != .nil
    | _ => false

def absurdLiteral (term : Term) : Bool :=
  match simpleNegativeGuts term with
  | some (.quote value) => value != .nil
  | some _ => false
  | none => term == .quote .nil

def complement : Term → Term
  | .call "NOT" (.cons arg .nil) => arg
  | term => unary "NOT" term

def hasComplement : Clause → Bool
  | [] => false
  | term :: tail => tail.contains (complement term) || hasComplement tail

def deduplicate : Clause → Clause
  | [] => []
  | head :: tail => if tail.contains head then deduplicate tail else head :: deduplicate tail

def removeSupersets (done : Goals) : Goals → Goals
  | [] => done.reverse
  | clause :: tail =>
      if (tail.any fun other => other.all clause.contains) ||
          (done.any fun other => other.all clause.contains) then
        removeSupersets done tail
      else
        removeSupersets (clause :: done) tail

/-- The clause cleanup result. Failure denotes an empty clause after absurd terms
are removed. The empty goal vector is a successful result when all goals close. -/
def cleanupGoals (goals : Goals) : Option Goals := do
  let normalized := goals.map (List.map (normalizeNots false))
  let remaining := normalized.filter (fun clause => !(clause.any obvious || hasComplement clause))
  let stripped := remaining.map (List.filter (fun term => !absurdLiteral term))
  if stripped.any List.isEmpty then none
  else some (removeSupersets [] (stripped.map deduplicate))

/-- The six world-step guards retain the fields they inspect. Supplied worlds
are checked independently of how they were produced. -/
inductive WorldStep where
  | simpleChangeWorld
  | enableDisable (theory : String)
  | createTheory (theory copyOf : String)
  | restrict (theory rule : String) (restrictions : List Term)
  | updateNoexec (add remove : List String)
  | cheapen (theory : String)

def WorldStep.shapeOk : WorldStep → Bool
  | .restrict _ _ restrictions => restrictions.all Term.syntaxOk
  | .updateNoexec add remove => add.all functionName && remove.all functionName
  | _ => true

inductive Tactic where
  | world (step : WorldStep)
  | cleanup
  | generalizeFirst (expr : Term) (name : String)
  | generalizeAll (expr : Term) (name : String)

inductive Skeleton where
  | original (goals : Goals)
  | step (goals : Goals) (tactic : Tactic) (history : Skeleton)

def Skeleton.goals : Skeleton → Goals
  | .original goals | .step goals _ _ => goals

def Skeleton.originalGoals : Skeleton → Goals
  | .original goals => goals
  | .step _ _ history => history.originalGoals

def goalsOk (ctx : Context) (goals : Goals) : Bool :=
  goals.all (fun clause => !clause.isEmpty && clause.all (termAt ctx))

def Tactic.sourceStepOk (ctx : Context) (tactic : Tactic) (old new : Goals) : Bool :=
  match tactic with
  | .world step => step.shapeOk && new == old
  | .cleanup => new != old && cleanupGoals old == some new
  | .generalizeFirst expr name =>
      match old with
      | [] => false
      | first :: rest =>
          let replacement := first.map (replaceTerm expr (.var name))
          termAt ctx expr && variableName name && !(first.any (occursFree name)) &&
            replacement != first && new == replacement :: rest
  | .generalizeAll expr name =>
      !old.isEmpty && termAt ctx expr && variableName name &&
        !(old.any fun goal => goal.any (occursFree name)) &&
        new == old.map (List.map (replaceTerm expr (.var name)))

def Skeleton.sourceOk (ctx : Context) : Skeleton → Bool
  | .original goals => goalsOk ctx goals
  | .step goals tactic history =>
      goalsOk ctx goals && tactic.sourceStepOk ctx history.goals goals && history.sourceOk ctx

/-- Local source guard on typed skeletons and ordered child conclusions.
World-list arity and environment checks are the separate static guard. -/
def sourceAccepts (ctx : Context) (method : String) (skeleton : Skeleton)
    (claim : Formula) (children : List Formula) : Bool :=
  method == "TACTIC.COMPILE-SKELETON" && skeleton.sourceOk ctx &&
    ((goalFormulas skeleton.originalGoals).any (fun goals => goals.contains claim)) &&
    goalFormulas skeleton.goals == some children

structure Input where
  worlds : List World
  method : String
  skeleton : Skeleton
  claim : Formula
  children : List Level1.Appeal


def instantiate (expr : Term) (name : String) (proof : Level1.Appeal) : Level1.Appeal :=
  let sigma := [(name, expr)]
  .node .instantiation (proof.claim.substitute sigma) [proof] (.substitution sigma)

def schema (f : Formula) : Level1.Appeal :=
  .node .propositionalSchema (.por (.pnot f) f) [] .none

def expand (left : Formula) (proof : Level1.Appeal) : Level1.Appeal :=
  .node .expansion (.por left proof.claim) [proof] .none

def cut (left right : Formula) (first second : Level1.Appeal) : Level1.Appeal :=
  .node .cut (.por left right) [first, second] .none

def commute (left right : Formula) (proof : Level1.Appeal) : Level1.Appeal :=
  cut right left proof (schema left)

def associate (a b c : Formula) (proof : Level1.Appeal) : Level1.Appeal :=
  .node .associativity (.por (.por a b) c) [proof] .none

def contract (f : Formula) (proof : Level1.Appeal) : Level1.Appeal :=
  .node .contraction f [proof] .none

/-- From `p ∨ (a ∨ a)` derive `p ∨ a` as in `build.disjoined-contraction`. -/
def disjoinedContract (p a : Formula) (proof : Level1.Appeal) : Level1.Appeal :=
  let pair := Formula.por p a
  let left := associate p a a proof
  let swapped := commute pair a left
  contract pair (associate p a pair (expand p swapped))

/-- Combine `¬a ∨ c` and `¬b ∨ c` using `build.merge-implications`'s Level 1 steps. -/
def mergeImplications (a b c : Formula) (left right : Level1.Appeal) : Level1.Appeal :=
  let neg := Formula.pnot (.por a b)
  let exposedB := commute (.por neg a) b (associate neg a b (schema (.por a b)))
  let replacedB := cut (.por neg a) c exposedB right
  let exposedA := commute (.por c neg) a (associate c neg a (commute (.por neg a) c replacedB))
  let replacedA := cut (.por c neg) c exposedA left
  let duplicate := associate c c neg (commute (.por c neg) c replacedA)
  disjoinedContract neg c (commute (.por c c) neg duplicate)

/-- Build `¬(term ≠ nil) ∨ clause` from a particular occurrence of the literal. -/
def memberImplies (term : Term) : Clause → Option Level1.Appeal
  | [] => none
  | head :: tail => do
      let neg := Formula.pnot (literal term)
      if head = term then
        let base := schema (literal term)
        match clauseFormula tail with
        | none => return base
        | some rest =>
          let left := associate rest neg (literal term) (expand rest base)
          let right := commute (.por rest neg) (literal term) left
          return commute (.por (literal term) rest) neg (associate (literal term) rest neg right)
      else
        let subproof ← memberImplies term tail
        let rest ← clauseFormula tail
        let swapped := commute neg rest subproof
        let left := associate (literal head) rest neg (expand (literal head) swapped)
        return commute (.por (literal head) rest) neg left

def subsetImplies (target : Clause) (goal : Formula) : Clause → Option Level1.Appeal
  | [] => none
  | [term] => memberImplies term target
  | term :: next :: tail => do
      let left ← memberImplies term target
      let right ← subsetImplies target goal (next :: tail)
      let rest ← clauseFormula (next :: tail)
      return mergeImplications (literal term) rest goal left right

/-- Lift a proved subclause to the exact ordered target using Level 1 appeals.
The search follows the cleaned vector and permits arbitrary literal order. -/
def weaken (inputs : List (Clause × Level1.Appeal)) (target : Clause) : Option Level1.Appeal := do
  let goal ← clauseFormula target
  if let some (_, exactProof) := inputs.find? (fun (_, proof) => proof.claim == goal) then
    return exactProof
  let (clause, proof) ← inputs.find? (fun (clause, _) => clause.all target.contains)
  let implication ← subsetImplies target goal clause
  let onRight := commute goal proof.claim (expand goal proof)
  return contract goal (cut goal goal onRight implication)

def Tactic.compileStep (tactic : Tactic) (old current : Goals)
    (proofs : List Level1.Appeal) : Option (List Level1.Appeal) :=
  match tactic, proofs with
  | .world _, _ => some proofs
  | .cleanup, _ => old.mapM (weaken (current.zip proofs))
  | .generalizeFirst expr name, proof :: rest => some (instantiate expr name proof :: rest)
  | .generalizeFirst .., [] => none
  | .generalizeAll expr name, _ => some (proofs.map (instantiate expr name))

/-- Walk from the current proof vector back to the original one. Check each
intermediate vector against the previous skeleton record. -/
def Skeleton.compileHistory : Skeleton → List Level1.Appeal → Option (List Level1.Appeal)
  | .original _, proofs => some proofs
  | .step current tactic history, proofs => do
      let prior ← tactic.compileStep history.goals current proofs
      if goalFormulas history.goals == some (prior.map Level1.Appeal.claim) then
        history.compileHistory prior
      else none

def Input.sourceOk (ctx : Context) (input : Input) : Bool :=
  worldsOk ctx input.worlds &&
    sourceAccepts ctx input.method input.skeleton input.claim (input.children.map Level1.Appeal.claim)

/-- Lower a supported skeleton to a checked Level 1 appeal in the same context. -/
def compile (ctx : Context) (input : Input) : Option Level1.Appeal := do
  if !(input.sourceOk ctx && Level1.Appeal.checkForest ctx input.children) then none else
    let original ← input.skeleton.compileHistory input.children
    if Level1.Appeal.checkForest ctx original then
      original.find? (fun proof => proof.claim == input.claim)
    else none

/-- The independently witnessed slice of the Level 11 rule. -/
def level : Level Input where
  check ctx input := (compile ctx input).map (fun _ => input.claim)

end Silmaril.Milawa.Level11
