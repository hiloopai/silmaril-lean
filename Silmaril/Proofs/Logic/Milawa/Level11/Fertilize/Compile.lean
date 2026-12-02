module

public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs
public import Silmaril.Logic.Milawa.Level1.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Fertilize.Proofs

open Level1 (Appeal)

def schema (f : Formula) : Appeal :=
  .node .propositionalSchema (.por (.pnot f) f) [] .none

def expand (left : Formula) (proof : Appeal) : Appeal :=
  .node .expansion (.por left proof.claim) [proof] .none

def cut (left right : Formula) (first second : Appeal) : Appeal :=
  .node .cut (.por left right) [first, second] .none

def commute (left right : Formula) (proof : Appeal) : Appeal :=
  cut right left proof (schema left)

def associate (a b c : Formula) (proof : Appeal) : Appeal :=
  .node .associativity (.por (.por a b) c) [proof] .none

def contract (f : Formula) (proof : Appeal) : Appeal :=
  .node .contraction f [proof] .none

def instantiateTheorem (f : Formula) (sigma : Substitution) : Appeal :=
  .node .instantiation (f.substitute sigma) [.node .theorem f [] .none] (.substitution sigma)

def reflexivity (x : Term) : Appeal :=
  instantiate x "X" (.node .axiom (Source.reflexivity (.var "X")) [] .none)

/-- Rotate `a ∨ (b ∨ c)` to `c ∨ (a ∨ b)`. -/
def rotate (a b c : Formula) (proof : Appeal) : Appeal :=
  commute (.por a b) c (associate a b c proof)

def unassociate (a b c : Formula) (proof : Appeal) : Appeal :=
  rotate b c a (rotate c a b (commute (.por a b) c proof))

def resolve (p a b : Formula) (pa implication : Appeal) : Appeal :=
  cut p b (commute p a pa) implication

/-- Use `p ∨ a` and `p ∨ (¬a ∨ b)` to prove `p ∨ b`. -/
def underCut (p a b : Formula) (pa rule : Appeal) : Appeal :=
  let pos := rotate b p a (expand b pa)
  let neg := rotate b p (.pnot a) (rotate p (.pnot a) b rule)
  let bp := Formula.por b p
  commute b p (contract bp (cut bp bp pos neg))

def modusPonens (a b : Formula) (proof implication : Appeal) : Appeal :=
  contract b (cut b b (commute b a (expand b proof)) implication)

def insertDoubleNeg (a b : Formula) (proof : Appeal) : Appeal :=
  let aa := Formula.pnot (.pnot a)
  commute b aa (cut b aa proof (commute aa (.pnot a) (schema (.pnot a))))

def memberImplies (term : Term) : Clause → Option Appeal
  | [] => none
  | head :: tail => do
    let a := literal term
    let neg := a.pnot
    if head = term then
      match clauseFormula tail with
      | none => return schema a
      | some rest => return rotate a rest neg (rotate rest neg a (expand rest (schema a)))
    else
      let proof ← memberImplies term tail
      let rest ← clauseFormula tail
      return rotate (literal head) rest neg (expand (literal head) (commute neg rest proof))

def mergeImplications (a b c : Formula) (fromA fromB : Appeal) : Appeal :=
  let neg := Formula.pnot (.por a b)
  let start := rotate neg a b (schema (.por a b))
  let consumeB := cut (.por neg a) c start fromB
  let consumeA := cut (.por c neg) c (rotate c neg a (commute (.por neg a) c consumeB)) fromA
  let repeated := rotate c c neg (commute (.por c neg) c consumeA)
  let rotated := rotate neg c c repeated
  contract (.por neg c) (associate neg c (.por neg c) (expand neg rotated))

def transitivityUnder (p : Formula) (x y z : Term) (xy yz : Appeal) : Appeal :=
  let rule := instantiateTheorem (Source.equalityTrans (.var "X") (.var "Y") (.var "Z"))
    [("X", x), ("Y", y), ("Z", z)]
  let yzEq := Formula.pequal y z
  let xzEq := Formula.pequal x z
  underCut p yzEq xzEq yz (underCut p (.pequal x y) (.por (.pnot yzEq) xzEq) xy (expand p rule))

def symmetryRule (x y : Term) : Appeal :=
  instantiateTheorem (Source.equalityComm (.var "X") (.var "Y")) [("X", x), ("Y", y)]

structure Rewrite where
  before : Term
  after : Term
  proof : Appeal

def Rewrite.equation (rewrite : Rewrite) : Formula := .pequal rewrite.before rewrite.after

inductive RewriteMode where
  | subterm (target replacement : Term)
  | substitution (bindings : List (String × Rewrite))

def RewriteMode.lookup (mode : RewriteMode) (term : Term) : Option Rewrite :=
  match mode with
  | .subterm target replacement =>
    if term = target then some ⟨target, replacement, schema (.pequal target replacement)⟩ else none
  | .substitution bindings =>
    match term with
    | .var name => bindings.lookup name
    | _ => none

def argumentImplication (args : List Rewrite) (result : Formula) : Formula :=
  args.foldr (fun row rest => .por (.pnot row.equation) rest) result

def dischargeArgs (p result : Formula) : List Rewrite → Appeal → Appeal
  | [], proof => proof
  | arg :: args, proof => dischargeArgs p result args
      (underCut p arg.equation (argumentImplication args result) arg.proof proof)

mutual
  /-- Lift equalities through the source replacement traversal. In a lambda
  body the substitutions on each side come from its paired actuals. -/
  def rewriteTerm (p : Formula) (mode : RewriteMode) (term : Term) : Rewrite :=
    if let some hit := mode.lookup term then hit else
      match term with
      | .var _ | .quote _ => ⟨term, term, expand p (reflexivity term)⟩
      | .call name args =>
        let pairs := rewriteArgs p mode args
        let left := Term.call name (Arguments.ofList (pairs.map Rewrite.before))
        let right := Term.call name (Arguments.ofList (pairs.map Rewrite.after))
        let result := Formula.pequal left right
        let rule := Appeal.node .functionalEquality (argumentImplication pairs result) [] .none
        ⟨left, right, dischargeArgs p result pairs (expand p rule)⟩
      | .lambda formals body actuals =>
        let pairs := rewriteArgs p mode actuals
        let left := Term.lambda formals body (Arguments.ofList (pairs.map Rewrite.before))
        let right := Term.lambda formals body (Arguments.ofList (pairs.map Rewrite.after))
        let rewritten := rewriteTerm p (.substitution (formals.zip pairs)) body
        let leftBeta := Appeal.node .betaReduction (.pequal left rewritten.before) [] .none
        let rightBeta := Appeal.node .betaReduction (.pequal right rewritten.after) [] .none
        let backwards := modusPonens (.pequal right rewritten.after) (.pequal rewritten.after right)
          rightBeta (symmetryRule right rewritten.after)
        let first := transitivityUnder p left rewritten.before rewritten.after
          (expand p leftBeta) rewritten.proof
        ⟨left, right, transitivityUnder p left rewritten.after right first (expand p backwards)⟩

  def rewriteArgs (p : Formula) (mode : RewriteMode) : Arguments → List Rewrite
    | .nil => []
    | .cons head tail => rewriteTerm p mode head :: rewriteArgs p mode tail
end

/-- From a term equality under `p`, make an implication from the new literal
to the old clause under the same disjunct. -/
def literalImplication (p goal : Formula) (original : Clause) (row : Rewrite) : Option Appeal := do
  let member ← memberImplies row.before original
  let old := literal row.before
  let newNil := Formula.pequal row.after (.quote .nil)
  let newNeg := Formula.pnot (literal row.after)
  let rule := instantiateTheorem (Source.substituteIntoNotEqual (.var "X") (.var "Y") (.var "Z"))
    [("X", row.after), ("Y", .quote .nil), ("Z", row.before)]
  let notEq := row.equation.pnot
  let pivotLeft := rotate old newNil notEq (rotate newNil notEq old rule)
  let moved := resolve p row.equation (.por old newNil) row.proof pivotLeft
  let disjoined := insertDoubleNeg newNil (.por p old) (rotate p old newNil moved)
  return unassociate newNeg p goal (cut (.por newNeg p) goal (rotate newNeg p old disjoined) member)

def clauseImplication (p goal : Formula) (original : Clause) :
    List Rewrite → Option Appeal
  | [] => none
  | [row] => literalImplication p goal original row
  | row :: next :: tail => do
    let head ← literalImplication p goal original row
    let rest ← clauseImplication p goal original (next :: tail)
    let restClaim := Level1.disjoin (literal next.after) (tail.map (literal ∘ Rewrite.after))
    return mergeImplications (literal row.after) restClaim (.por p goal) head rest

def selectHypothesis (a b : Term) (original : Clause) (goal : Formula) : Option Appeal := do
  let forward := original.contains (negativeEquality a b)
  let (lhs, rhs) := if forward then (a, b) else (b, a)
  let hyp := negativeEquality lhs rhs
  let rule := instantiateTheorem (Source.hypothesis (.var "X") (.var "Y"))
    [("X", lhs), ("Y", rhs)]
  let member ← memberImplies hyp original
  let direction := Formula.pequal lhs rhs
  let selected := cut direction goal rule member
  if forward then return selected
  else
    let desired := Formula.pequal a b
    return commute goal desired (resolve goal direction desired
      (commute direction goal selected) (symmetryRule lhs rhs))

def buildFirst (extras : Extras) (original : Clause) (child : Appeal) : Option Appeal := do
  let goal ← clauseFormula original
  let equality := Formula.pequal extras.target extras.replacement
  let p := equality.pnot
  let rows := original.map (rewriteTerm p (.subterm extras.target extras.replacement))
  let transport ← clauseImplication p goal original rows
  let conditional := modusPonens child.claim (.por p goal) child transport
  let conclusion ← selectHypothesis extras.target extras.replacement original goal
  return contract goal (cut goal goal conclusion conditional)

def compileStep (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  match old, children with
  | original :: rest, child :: tail =>
    if sourceStepOk ctx extras (original :: rest) current && builderOk ctx &&
        (goalFormulas current == some ((child :: tail).map Appeal.claim)) &&
        Appeal.checkForest ctx (child :: tail) then
      match buildFirst extras original child with
      | none => none
      | some first =>
        let prior := first :: tail
        if goalFormulas (original :: rest) == some (prior.map Appeal.claim) &&
            Appeal.checkForest ctx prior then some prior
        else none
    else none
  | _, _ => none

variable {ctx : Context} {extras : Extras} {old current : Goals} {children prior : List Appeal}

theorem compileStep_checked (compiled : compileStep ctx extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ builderOk ctx = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      ∃ first, prior = first :: children.drop 1 := by
  cases old with
  | nil => cases compiled
  | cons original rest =>
    cases children with
    | nil => cases compiled
    | cons child tail =>
      simp only [compileStep] at compiled
      split at compiled
      next valid =>
        simp only [Bool.and_eq_true] at valid
        cases first : buildFirst extras original child with
        | none => simp [first] at compiled
        | some proof =>
          simp only [first] at compiled
          split at compiled
          next checks =>
            obtain rfl := Option.some.inj compiled
            obtain ⟨ordered, checked⟩ := Bool.and_eq_true_iff.mp checks
            exact ⟨valid.1.1.1, valid.1.1.2, beq_iff_eq.mp ordered, checked, proof, rfl⟩
          next => cases compiled
      next => cases compiled

theorem compileStep_derives (compiled : compileStep ctx extras old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal := by
  have checked := (compileStep_checked compiled).2.2.2.1
  clear compiled
  obtain ⟨appeal, mem, rfl⟩ := List.mem_map.mp member
  clear member
  apply Level1.level_contract (Level1.accepts_iff.mpr ⟨?_, rfl⟩)
  induction prior with
  | nil => cases mem
  | cons first tail ih =>
    have h := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact ih h.2 mem

end Silmaril.Milawa.Level11.Fertilize.Proofs
