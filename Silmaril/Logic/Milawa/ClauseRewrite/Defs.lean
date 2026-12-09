module

public import Silmaril.Logic.Milawa.World.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite

def literal (term : Term) : Formula := .pnot (.pequal term (.quote .nil))

def clause : List Term → Option Formula
  | [] => none
  | head :: tail => some (Level1.disjoin (literal head) (tail.map literal))

def termAtbl (ctx : Context) (term : Term) : Bool :=
  term.wellFormed ctx.hasArity (fun _ => true)

/-- The hypothesis lists of the current step, in their original order. -/
structure Hypbox where
  left : List Term := []
  right : List Term := []
  deriving DecidableEq, Repr

/-- Source trace fields for the supported branches. The first four constructors
have NIL extras. Unary argument congruence has exactly one subtrace. -/
inductive Trace where
  | fail (box : Hypbox) (lhs rhs : Term) (iffp : Bool)
  | betaReduction (box : Hypbox) (lhs rhs : Term) (iffp : Bool)
  | lambdaEquivByArgs (box : Hypbox) (lhs rhs : Term) (iffp : Bool) (arg : Trace)
  | transitivity (box : Hypbox) (lhs rhs : Term) (iffp : Bool) (first second : Trace)
  /-- IFF CREWRITE-RULE with a list of FORCE leaves. Each leaf has this box,
  its corresponding hypothesis as LHS, quoted T as RHS, and NIL extras. -/
  | forcedRule (box : Hypbox) (lhs rhs : Term) (rule : Rule) (sigma : Substitution)
      (hypotheses : List Term)
  /-- A conditional rule with the zero-backchain variable relief trace at
  each hypothesis position: TRANSITIVITY of WEAKENING(FAIL) and FORCE. -/
  | forcedVariableRule (box : Hypbox) (lhs rhs : Term) (rule : Rule) (sigma : Substitution)
      (hypotheses : List Term)
  deriving DecidableEq, Repr

/-- The scoped evaluator admits variables and unary identity applications with variable
actuals. In both rewriters the actual is unchanged and the ground-evaluation branch
is bypassed. Syntax and arities are checked by the caller. -/
def variableBeta (enabled : Bool) : Term → Option Term
  | term@(.var _) => some term
  | term@(.lambda [formal] (.var body) (.cons actual@(.var _) .nil)) =>
    if formal == body then some (if enabled then actual else term) else none
  | _ => none

def appendDisjunct (first : Formula) (rest : Option Formula) : Formula :=
  rest.elim first (.por first)

def prependDisjunct (first : Option Formula) (rest : Formula) : Formula :=
  first.elim rest (fun f => .por f rest)

/-- The result is the remaining todo clause followed by the updated done clause. -/
def resultGoal (rhs : Term) (box : Hypbox) : Formula :=
  prependDisjunct (clause box.left) (Level1.disjoin (literal rhs) (box.right.map literal))

/-- The original goal groups the todo and done clauses separately. -/
def originalGoal (lhs : Term) (box : Hypbox) : Formula :=
  appendDisjunct (Level1.disjoin (literal lhs) (box.left.map literal)) (clause box.right)

structure Transition where
  lhs : Term
  rhs : Term
  box : Hypbox
  deriving DecidableEq, Repr

/-- The clause-builder boundary at a todo/done state. -/
def stateGoal (todo done : List Term) : Option Formula :=
  match todo with
  | [] => clause done
  | lhs :: rest => some (originalGoal lhs ⟨rest, done⟩)

def betaAppeal (lhs rhs : Term) : Level1.Appeal :=
  .node .betaReduction (.pequal lhs rhs) [] .none

def Transition.BetaEvidence (ctx : Context) (step : Transition) : Prop :=
  step.lhs ≠ step.rhs →
    Level1.level.Accepts ctx (betaAppeal step.lhs step.rhs)
      (.pequal step.lhs step.rhs)

/-- A builder-order chain over exact formulas, with a checked beta step at
every changed position. The options represent a possibly empty clause state. -/
inductive RewindChain (ctx : Context) : Option Formula → List Transition → Option Formula → Prop
  | nil (goal : Option Formula) : RewindChain ctx goal [] goal
  | cons {next goal : Option Formula} {step : Transition} {rest : List Transition} :
      next = some (resultGoal step.rhs step.box) →
      step.BetaEvidence ctx →
      RewindChain ctx (some (originalGoal step.lhs step.box)) rest goal →
      RewindChain ctx next (step :: rest) goal

/-- A normal source CCStep with a rewrite trace and no contradiction. -/
structure Step extends Transition where
  trace : Trace
  deriving DecidableEq, Repr

/-- The source starts from the last processed literal. Each new RHS is
prepended to the done clause and each step is prepended to the record. -/
def scan (makeStep : Term → Hypbox → Option Step) :
    List Term → List Term → List Step → Option (List Term × List Step)
  | [], done, steps => some (done, steps)
  | lhs :: todo, done, steps => do
    let step ← makeStep lhs ⟨todo, done⟩
    scan makeStep todo (step.rhs :: done) (step :: steps)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot
open Level1 (Appeal)

def cut (b c : Formula) (positive negative : Appeal) : Appeal :=
  .node .cut (b ⋎ c) [positive, negative] .none

def commute (a b : Formula) (proof : Appeal) : Appeal :=
  cut b a proof (.node .propositionalSchema (∼a ⋎ a) [] .none)

def associateLeft (a b c : Formula) (proof : Appeal) : Appeal :=
  .node .associativity ((a ⋎ b) ⋎ c) [proof] .none

def associateRight (a b c : Formula) (proof : Appeal) : Appeal :=
  let proof := associateLeft c a b (commute (a ⋎ b) c proof)
  commute (b ⋎ c) a (associateLeft b c a (commute (c ⋎ a) b proof))

def expand (a : Formula) (proof : Appeal) : Appeal :=
  .node .expansion (a ⋎ proof.claim) [proof] .none

def contract (a : Formula) (proof : Appeal) : Appeal :=
  .node .contraction a [proof] .none

def contractRight (p a : Formula) (proof : Appeal) : Appeal :=
  let proof := commute (p ⋎ a) a (associateLeft p a a proof)
  contract (p ⋎ a) (associateLeft p a (p ⋎ a) (expand p proof))

/-- BUILD.DISJOINED-COMMUTE-OR, expanded into the Level 1 rules. -/
def commuteRight (p a b : Formula) (proof : Appeal) : Appeal :=
  let proof := associateLeft p a b proof
  let proof := associateLeft a (p ⋎ a) b (expand a proof)
  let proof := commute (a ⋎ (p ⋎ a)) b proof
  let proof := associateLeft b a (p ⋎ a) proof
  let proof := associateLeft (b ⋎ a) p a proof
  let proof := commute ((b ⋎ a) ⋎ p) a proof
  let proof := associateLeft b a ((b ⋎ a) ⋎ p) (expand b proof)
  let proof := associateLeft (b ⋎ a) (b ⋎ a) p proof
  contractRight p (b ⋎ a) (commute ((b ⋎ a) ⋎ (b ⋎ a)) p proof)

/-- The exact clause of THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL. -/
def substituteIntoNotPequal : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .pequal x y ⋎ ∼(.pequal z x) ⋎ ∼(.pequal z y)

def betaImplication (lhs rhs : Term) : Appeal :=
  let equal := Formula.pequal lhs rhs
  let rhsNil := Formula.pequal rhs (.quote .nil)
  let lhsLit := literal lhs
  let sigma := [("X", rhs), ("Y", .quote .nil), ("Z", lhs)]
  let schema := Level1.Appeal.node .theorem substituteIntoNotPequal [] .none
  let instanceProof := Level1.Appeal.node .instantiation
    (substituteIntoNotPequal.substitute sigma) [schema] (.substitution sigma)
  let conditional := associateRight (∼equal) lhsLit rhsNil
    (commute rhsNil (∼equal ⋎ lhsLit) instanceProof)
  let beta := betaAppeal lhs rhs
  let beta := commute (lhsLit ⋎ rhsNil) equal (expand (lhsLit ⋎ rhsNil) beta)
  let result := contract (lhsLit ⋎ rhsNil) (cut (lhsLit ⋎ rhsNil) (lhsLit ⋎ rhsNil) beta conditional)
  commute lhsLit rhsNil result

def undoBeta (lhs rhs : Term) (suffix : Option Formula) (proof : Appeal) : Appeal :=
  if lhs = rhs then proof else
    let implication := betaImplication lhs rhs
    match suffix with
    | some tail => cut (literal lhs) tail implication proof
    | none =>
      let lhsLit := literal lhs
      let proof := commute lhsLit (literal rhs) (expand lhsLit proof)
      contract lhsLit (cut lhsLit lhsLit implication proof)

/-- Move a processed head to the front of the done list, preserving both groups.
This is the clause-only permutation used before unwinding Level 9. -/
def advance (term : Term) (box : Hypbox) (proof : Appeal) : Appeal :=
  let a := literal term
  match clause box.left, clause box.right with
  | none, _ => proof
  | some left, none => commute a left proof
  | some left, some right =>
    let proof := associateRight a left right proof
    let proof := associateRight left right a (commute a (left ⋎ right) proof)
    commuteRight left right a proof

/-- Undo one step in source builder order. For a changed head the generated
proof has a Level 1 BETA-REDUCTION leaf at the exact endpoints. -/
def rewind (lhs rhs : Term) (box : Hypbox) (proof : Appeal) : Appeal :=
  let old := literal lhs
  let new := literal rhs
  match clause box.left, clause box.right with
  | none, suffix => undoBeta lhs rhs suffix proof
  | some left, none => undoBeta lhs rhs (some left) (commute left new proof)
  | some left, some right =>
    let proof := commuteRight left new right proof
    let proof := commute (left ⋎ right) new (associateLeft left right new proof)
    associateLeft old left right (undoBeta lhs rhs (some (left ⋎ right)) proof)

/-- Follow the exact result/original formula snapshots, starting at clause-prime. -/
def rewindSteps (proof : Appeal) : List Transition → Option Appeal
  | [] => some proof
  | step :: rest => do
    if proof.claim != resultGoal step.rhs step.box then none else
      rewindSteps (rewind step.lhs step.rhs step.box proof) rest

/-- A checked predecessor adapter for generated Level 1 appeals. -/
def checkWitness (ctx : Context) (goal : Formula) (children : List Appeal)
    (candidate : Appeal) : Option Appeal :=
  if Level1.Appeal.checkForest ctx children && candidate.claim == goal && candidate.checkTree ctx
  then some candidate else none

end Silmaril.Milawa.ClauseRewrite
