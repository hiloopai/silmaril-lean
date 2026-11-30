module

public import Silmaril.Logic.Temporal.TLA.DataElab.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Levels.Defs
public import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
import Silmaril.Logic.Temporal.TLA.Surface.Parser.Lexer

/-! Scoped, constant-level TLA+ proof obligations over the data denotation. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd

open Resolution DataElab

universe u

public section

abbrev noPrimitives : DataElab.ExternalSignature := fun _ => none

abbrev Proposition := CheckedExpr noPrimitives

structure Interpretation (V : Type u) where
  operations : DataOperations V
  booleans : Booleans V

/-- Truth in a single interpretation of the landed data semantics. -/
@[expose] noncomputable def Proposition.holds {V : Type u} (proposition : Proposition)
    (model : Interpretation V) (valuation : Valuation V) : Prop :=
  proposition.eval model.operations model.booleans (fun _ _ admitted => nomatch admitted)
    valuation = model.booleans.trueValue

structure Assumption where
  unit : Nat
  name : Option Surface.Ident
  proposition : Proposition

structure LocalHypothesis where
  label : Option Surface.Ident
  proposition : Proposition

/-- A numeric proof-step name, interpreted in its lexical proof scope. -/
structure StepName where
  level : Nat
  label : Surface.Ident
  deriving DecidableEq, BEq, Repr

/-- Hypothesis and step labels are relative to the current theorem's proof. -/
inductive FactRef where
  | assumption (unit : Nat)
  | hypothesis (label : Surface.Ident)
  | theoremDecl (unit : Nat)
  | step (name : StepName)
  deriving DecidableEq, Repr

/-- The status of a source proof leaf after scope checking. -/
inductive Unresolved where
  | missing
  | omitted
  | obvious
  | byFacts (only : Bool) (facts : List FactRef)
  deriving DecidableEq, Repr

/-- A sequence of formula assertions with their own proofs, ending in a leaf.
For a sequence of assertions, the final leaf is the proof of QED. -/
inductive FormulaProof where
  | leaf (status : Unresolved)
  | step (name : StepName) (goal : Proposition) (proof rest : FormulaProof)

structure FormulaStep where
  label : Surface.Ident
  goal : Proposition
  proof : FormulaProof

def FormulaProof.conclusion : FormulaProof → Unresolved
  | .leaf status => status
  | .step _ _ _ rest => rest.conclusion

def FormulaProof.steps : FormulaProof → List FormulaStep
  | .leaf _ => []
  | .step name goal proof rest => ⟨name.label, goal, proof⟩ :: rest.steps

/-- The flat proof leaf or the QED leaf of this assertion. -/
def FormulaStep.sourceProof (step : FormulaStep) : Unresolved :=
  step.proof.conclusion

structure TheoremStatement where
  private mk ::
  unit : Nat
  name : Option Surface.Ident
  hypotheses : List LocalHypothesis
  goal : Proposition
  proof : FormulaProof

structure Obligation extends TheoremStatement where
  private mk ::
  private moduleAssumptions : List Assumption

structure Context where
  private mk ::
  assumptions : List Assumption
  private statements : List TheoremStatement

/-- The flat proof leaf or the QED leaf of this theorem. -/
def Obligation.sourceProof (obligation : Obligation) : Unresolved :=
  obligation.proof.conclusion

/-- The outermost assertions before QED. -/
def Obligation.proofSteps (obligation : Obligation) : List FormulaStep :=
  obligation.proof.steps

private def Context.obligation (context : Context) (statement : TheoremStatement) : Obligation :=
  ⟨statement, context.assumptions⟩

def Context.theorems (context : Context) : List Obligation :=
  context.statements.map context.obligation

/-- The module assumptions preceding this theorem in source order. -/
def Obligation.assumptions (obligation : Obligation) : List Assumption :=
  obligation.moduleAssumptions.filter (fun fact => fact.unit < obligation.unit)

/-- A premise-checking goal with the same module and local context. -/
def Obligation.withGoal (obligation : Obligation) (goal : Proposition) : Obligation :=
  ⟨{ obligation.toTheoremStatement with goal }, obligation.moduleAssumptions⟩

/-- A theorem judgment under its preceding module assumptions and local hypotheses,
for every valuation in the chosen data interpretation. -/
@[expose] def Obligation.Valid {V : Type u} (obligation : Obligation)
    (model : Interpretation V) : Prop :=
  ∀ valuation : Valuation V,
    (∀ fact ∈ obligation.assumptions, fact.proposition.holds model valuation) →
    (∀ hypothesis ∈ obligation.hypotheses, hypothesis.proposition.holds model valuation) →
    obligation.goal.holds model valuation

theorem Obligation.holds_of_valid_withGoal {V : Type u} {obligation : Obligation}
    {goal : Proposition} {model : Interpretation V} {valuation : Valuation V}
    (valid : (obligation.withGoal goal).Valid model)
    (assumptions : ∀ fact ∈ obligation.assumptions, fact.proposition.holds model valuation)
    (hypotheses : ∀ hyp ∈ obligation.hypotheses, hyp.proposition.holds model valuation) :
    goal.holds model valuation :=
  valid valuation assumptions hypotheses

/-- Evidence provided by a Lean caller for the denoted judgment. -/
structure SuppliedEvidence {V : Type u} (obligation : Obligation)
    (model : Interpretation V) : Prop where
  valid : obligation.Valid model

/-- Exact reuse of in-scope facts and independently certified theorems. -/
inductive ExactCertificate : Obligation → Type where
  | assumption {obligation : Obligation} (premise : Assumption)
      (inScope : premise ∈ obligation.assumptions)
      (termEq : premise.proposition.term = obligation.goal.term) : ExactCertificate obligation
  | hypothesis {obligation : Obligation} (premise : LocalHypothesis)
      (inScope : premise ∈ obligation.hypotheses)
      (termEq : premise.proposition.term = obligation.goal.term) : ExactCertificate obligation
  | theoremDecl {obligation : Obligation} (earlier : Obligation)
      (certificate : ExactCertificate earlier) (before : earlier.unit < obligation.unit)
      (inScope : earlier.assumptions ⊆ obligation.assumptions) (closed : earlier.hypotheses = [])
      (termEq : earlier.goal.term = obligation.goal.term) : ExactCertificate obligation
  | applyRule {obligation : Obligation} (earlier : Obligation)
      (certificate : ExactCertificate earlier) (before : earlier.unit < obligation.unit)
      (inScope : earlier.assumptions ⊆ obligation.assumptions)
      (premises : (hypothesis : LocalHypothesis) → hypothesis ∈ earlier.hypotheses →
        ExactCertificate (obligation.withGoal hypothesis.proposition))
      (termEq : earlier.goal.term = obligation.goal.term) : ExactCertificate obligation
  | step {obligation : Obligation} (goal : Proposition)
      (certificate : ExactCertificate (obligation.withGoal goal))
      (termEq : goal.term = obligation.goal.term) : ExactCertificate obligation

inductive Diagnostic where
  | parse (error : Surface.Parser.Diagnostic)
  | imports
  | unsupportedUnit (unit : Nat)
  | unsupportedStatement (unit : Nat)
  | unsupportedProof (unit : Nat)
  | unsupportedCitation (unit : Nat)
  | noncanonicalProofLevel (span : Surface.Parser.Span)
  | nameConflict (unit : Nat) (name : Surface.Ident)
  | duplicateHypothesisLabel (unit : Nat) (label : Surface.Ident)
  | duplicateStepLabel (unit level : Nat) (label : Surface.Ident)
  | factNotInScope (unit : Nat) (name : Surface.Ident)
  | hypothesisNotInScope (unit : Nat) (owner label : Surface.Ident)
  | stepNotInScope (unit level : Nat) (label : Surface.Ident)
  | resolution (error : Resolution.Diagnostic)
  | levels (error : Levels.Diagnostic)
  | missingLevel (site : Site)
  | expectedConstant (site : Site) (actual : Levels.Level)
  | lowering (error : DataElab.Diagnostic)
  deriving Repr

end

open Surface

private inductive StatementKind (α : Type) where
  | assumption
  | theoremDecl (proof : α)

private inductive ProofPlan where
  | leaf (source : Option Proof)
  | step (name : StepName) (goal : Nat) (proof rest : ProofPlan)

private structure StatementPlan where
  unit : Nat
  kind : StatementKind ProofPlan
  name : Option Ident
  goal : Nat
  hypotheses : List (Nat × Option Ident)

/-- A generated identifier containing a colon cannot be named by the parser. -/
private def expressionUnit (index : Nat) (name : Option Ident) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident (name.getD s!"proof:{index}") []) body)

mutual
private def projectProof (unit : Nat) (prefixUnits : Array ModuleUnit) (proof : Option Proof) :
    Except Diagnostic (Array ModuleUnit × ProofPlan) := do
  let some (.steps steps qedLabel qed) := proof | return (prefixUnits, .leaf proof)
  let some { label := ⟨.explicit level, _⟩, .. } := steps.head?
    | throw (.unsupportedProof unit)
  -- SANY reads proof levels as signed Java integers.
  unless level < 2 ^ 31 do throw (.unsupportedProof unit)
  projectSteps unit level qedLabel qed [] prefixUnits steps
termination_by sizeOf proof

private def projectSteps (unit level : Nat) (qedLabel : StepLabel) (qed : Option Proof)
    (labels : List Ident) (projected : Array ModuleUnit) (steps : List ProofStep) :
    Except Diagnostic (Array ModuleUnit × ProofPlan) := do
  match steps with
  | ⟨⟨.explicit stepLevel, some label⟩, .assert (.expr goal) proof⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    let index := projected.size
    let (withProof, plan) ← projectProof unit (projected.push (expressionUnit index none goal)) proof
    let (withRest, tail) ← projectSteps unit level qedLabel qed (label :: labels) withProof rest
    return (withRest, .step ⟨level, label⟩ index plan tail)
  | [] =>
    match qedLabel with
    | ⟨.explicit qedLevel, name⟩ =>
      unless qedLevel == level do throw (.unsupportedProof unit)
      if let some label := name then
        if labels.contains label then throw (.duplicateStepLabel unit level label)
    | ⟨.current, none⟩ => pure ()
    | _ => throw (.unsupportedProof unit)
    if let some (.steps ..) := qed then throw (.unsupportedProof unit)
    return (projected, .leaf qed)
  | _ => throw (.unsupportedProof unit)
termination_by sizeOf steps
end

/-- Project expressions to nullary definitions for the existing resolver and lowerer.
Local hypotheses and step goals get fresh private-to-the-projection names. -/
private def project (source : Surface.Module) :
    Except Diagnostic (Surface.Module × List StatementPlan) := do
  unless source.extendsModules.isEmpty do throw .imports
  let mut projected := #[]
  let mut plans := []
  let mut names : List Ident := []
  for (unit, index) in source.units.zipIdx do
    let (kind, name, hypotheses, goal) :
        StatementKind (Option Proof) × Option Ident × List (Option Ident × Expr) × Expr ← match unit with
      | .assumption name body => pure (.assumption, name, [], body)
      | .theoremDecl ⟨name, statement, proof⟩ =>
        match statement with
        | .expr goal => pure (.theoremDecl proof, name, [], goal)
        | .assumeProve .plain hypotheses .plain goal =>
          let hypotheses ← hypotheses.mapM fun
            | .statement (.expr (.labeled ⟨label, []⟩ expression)) =>
              if name.isSome then pure (some label, expression) else throw (.unsupportedStatement index)
            | .statement (.expr (.labeled ..)) => throw (.unsupportedStatement index)
            | .statement (.expr expression) => pure (none, expression)
            | _ => throw (.unsupportedStatement index)
          pure (.theoremDecl proof, name, hypotheses, goal)
        | _ => throw (.unsupportedStatement index)
      | .constants _ | .variables _ | .definition (.operator ..) =>
        projected := projected.push unit
        continue
      | _ => throw (.unsupportedUnit index)
    if let some name := name then
      if names.contains name then throw (.nameConflict index name)
      names := name :: names
    let mut locals := []
    let mut labels := []
    for (label, hypothesis) in hypotheses do
      if let some label := label then
        if labels.contains label then throw (.duplicateHypothesisLabel index label)
        labels := label :: labels
      locals := (projected.size, label) :: locals
      projected := projected.push (expressionUnit projected.size none hypothesis)
    let (kind, withSteps) : StatementKind ProofPlan × Array ModuleUnit ← match kind with
      | .assumption => pure (.assumption, projected)
      | .theoremDecl proof => do
        let (withSteps, plan) ← projectProof index projected proof
        pure (.theoremDecl plan, withSteps)
    projected := withSteps
    let goalIndex := projected.size
    -- Steps see the preceding module declarations. Only formula statements bind an expression name.
    projected := projected.push (expressionUnit goalIndex
      (if hypotheses.isEmpty then name else none) goal)
    plans := ⟨index, kind, name, goalIndex, locals.reverse⟩ :: plans
  return ({ source with units := projected.toList }, plans.reverse)

private def resolveLeaf (unit : Nat) (name : Option Ident) (hypotheses : List LocalHypothesis)
    (known : List (Ident × FactRef)) (visible : List StepName) :
    Option Proof → Except Diagnostic Unresolved
  | none => pure .missing
  | some .omitted => pure .omitted
  | some .obvious => pure .obvious
  | some (.steps ..) => throw (.unsupportedProof unit)
  | some (.byFacts only citations) => do
    unless citations.defs.isEmpty && !citations.facts.isEmpty do
      throw (.unsupportedCitation unit)
    let facts ← citations.facts.mapM fun
      | .expr (.ref (.operator (.ident cited)) [] []) =>
        match known.lookup cited with
        | some fact => pure fact
        | none => throw (.factNotInScope unit cited)
      | .expr (.ref (.operator (.ident owner)) [] [.named (.ident label) []]) =>
        if name == some owner && hypotheses.any (·.label == some label) then
          pure (.hypothesis label)
        else throw (.hypothesisNotInScope unit owner label)
      | .expr (.ref (.step ⟨.explicit citedLevel, label⟩) [] []) =>
        let cited : StepName := ⟨citedLevel, label⟩
        if visible.contains cited then pure (.step cited)
        else throw (.stepNotInScope unit citedLevel label)
      | _ => throw (.unsupportedCitation unit)
    return .byFacts only facts

private def lower (registry : CheckedRegistry) (levels : Levels.CheckedLevels)
    (maxDepth index : Nat) : Except Diagnostic Proposition := do
  let site : Site := ⟨registry.root, [.unit index]⟩
  let id := BindingId.declared site
  let some level := levels.operatorAt id | throw (.missingLevel site)
  unless level.result.floor = .constant do throw (.expectedConstant site level.result.floor)
  (DataElab.lowerDefinition registry noPrimitives maxDepth id).mapError .lowering

private def resolveProof (lowerGoal : Nat → Except Diagnostic Proposition)
    (scopeLeaf : List StepName → Option Proof → Except Diagnostic Unresolved)
    (visible : List StepName) : ProofPlan → Except Diagnostic FormulaProof
  | .leaf source => return .leaf (← scopeLeaf visible source)
  | .step name index proof rest => do
    let goal ← lowerGoal index
    let child ← resolveProof lowerGoal scopeLeaf visible proof
    let tail ← resolveProof lowerGoal scopeLeaf (name :: visible) rest
    return .step name goal child tail

-- The parser converts numeric levels to Nat. SANY resolves a padded reference
-- such as <01>a differently from <1>a, so require canonical spellings here.
private def checkLevelSpellings (source : String) : Except Diagnostic Unit := do
  let tokens ← (Surface.Parser.tokenize source).mapError .parse
  for token in tokens do
    if token.kind == .step || token.kind == .stepRef then
      if token.text.startsWith "<0" && token.text.toList[2]?.any Char.isDigit then
        throw (.noncanonicalProofLevel token.span)

/-- Prepare obligations for a single parsed source module. Source proof text
is scoped here and can be passed to the separate exact checker. -/
public def prepare (source : String) (maxDepth : Nat := 64) : Except Diagnostic Context := do
  let parsed ← (Surface.Parser.parseModule source).mapError .parse
  let (projected, plans) ← project parsed
  if plans.any (fun plan => match plan.kind with
      | .theoremDecl (.step ..) => true
      | _ => false) then
    checkLevelSpellings source
  let registry ← (Resolution.resolveWith .levelSyntax
    [(parsed.name, .parsed projected [])] parsed.name).mapError .resolution
  let levels ← (Levels.check registry).mapError .levels
  let mut known := []
  let mut assumptions := []
  let mut theorems := []
  for plan in plans do
    if let some name := plan.name then
      if !plan.hypotheses.isEmpty &&
          ((registry.moduleAt parsed.name).bind (·.bindingAt (.ident name))).isSome then
        throw (.nameConflict plan.unit name)
    let goal ← lower registry levels maxDepth plan.goal
    let fact ← match plan.kind with
      | .assumption =>
        assumptions := ⟨plan.unit, plan.name, goal⟩ :: assumptions
        pure (.assumption plan.unit)
      | .theoremDecl proof =>
        let hypotheses ← plan.hypotheses.mapM fun (index, label) => do
          return ⟨label, ← lower registry levels maxDepth index⟩
        let proof ← resolveProof (lower registry levels maxDepth)
          (resolveLeaf plan.unit plan.name hypotheses known) [] proof
        theorems := ⟨plan.unit, plan.name, hypotheses, goal, proof⟩ :: theorems
        pure (.theoremDecl plan.unit)
    if let some name := plan.name then
      known := (name, fact) :: known
  return ⟨assumptions.reverse, theorems.reverse⟩

/-- Compare a small fragment of expanded expressions. Every successful match
contains an equality of the actual evaluated terms. -/
private def matchTerm (left right : Term noPrimitives) : Option (PLift (left = right)) :=
  match left, right with
  | .rigid x, .rigid y => if h : x = y then some ⟨congrArg Term.rigid h⟩ else none
  | .numeral x, .numeral y => if h : x = y then some ⟨congrArg Term.numeral h⟩ else none
  | .boolean x, .boolean y => if h : x = y then some ⟨congrArg Term.boolean h⟩ else none
  | .eq n l r, .eq m l' r' => do
    if hn : n = m then
      let ⟨hl⟩ ← matchTerm l l'
      let ⟨hr⟩ ← matchTerm r r'
      return ⟨by
        cases hn
        cases hl
        cases hr
        rfl⟩
    else none
  | _, _ => none

private abbrev CertifiedStep (obligation : Obligation) :=
  StepName × ((goal : Proposition) × ExactCertificate (obligation.withGoal goal))

private def Obligation.checkFact (obligation : Obligation)
    (steps : List (CertifiedStep obligation)) :
    FactRef → Option (ExactCertificate obligation)
  | .assumption unit => do
    let ⟨premise, inScope⟩ ← obligation.assumptions.attach.find? (·.val.unit == unit)
    let ⟨termEq⟩ ← matchTerm premise.proposition.term obligation.goal.term
    return .assumption premise inScope termEq
  | .hypothesis label => do
    let ⟨premise, inScope⟩ ← obligation.hypotheses.attach.find? (·.val.label == some label)
    let ⟨termEq⟩ ← matchTerm premise.proposition.term obligation.goal.term
    return .hypothesis premise inScope termEq
  | .theoremDecl _ => none
  | .step name => do
    let some (_, ⟨goal, certificate⟩) := steps.find? (·.1 == name) | none
    let ⟨termEq⟩ ← matchTerm goal.term obligation.goal.term
    return .step goal certificate termEq

private def Obligation.checkProof (obligation : Obligation)
    (checkLeaf : (goal : Proposition) → List (CertifiedStep obligation) → List FactRef →
      Option (ExactCertificate (obligation.withGoal goal)))
    (goal : Proposition) (checked : List (CertifiedStep obligation)) :
    FormulaProof → Option (ExactCertificate (obligation.withGoal goal))
  | .leaf (.byFacts _ facts) => checkLeaf goal checked facts
  | .leaf _ => none
  | .step name asserted proof rest => do
    let certificate ← obligation.checkProof checkLeaf asserted checked proof
    -- A child returns evidence for its assertion, and its local steps go out of scope.
    obligation.checkProof checkLeaf goal ((name, ⟨asserted, certificate⟩) :: checked) rest

/-- Check exact single citations of module assumptions, local hypotheses and
earlier certified steps visible in the current proof block. -/
public def Obligation.checkExact (obligation : Obligation) : Option (ExactCertificate obligation) :=
  obligation.checkProof (fun goal steps facts => match facts with
    | [fact] => (obligation.withGoal goal).checkFact steps fact
    | _ => none) obligation.goal [] obligation.proof

private theorem Context.assumptions_mono (context : Context) {earlier current : TheoremStatement}
    (before : earlier.unit < current.unit) :
    (context.obligation earlier).assumptions ⊆ (context.obligation current).assumptions := by
  intro _ member
  rcases List.mem_filter.mp member with ⟨inModule, earlierScope⟩
  exact List.mem_filter.mpr ⟨inModule,
    decide_eq_true (Nat.lt_trans (of_decide_eq_true earlierScope) before)⟩

private abbrev CertifiedTheorem (context : Context) :=
  (statement : TheoremStatement) × ExactCertificate (context.obligation statement)

private abbrev CheckedTheorem (context : Context) :=
  (statement : TheoremStatement) × Option (ExactCertificate (context.obligation statement))

private def findCertified {context : Context} (checked : List (CheckedTheorem context)) (unit : Nat) :
    Option (CertifiedTheorem context) := do
  let ⟨earlier, some proof⟩ ← checked.find? (·.1.unit == unit) | none
  return ⟨earlier, proof⟩

private def Context.checkTheorem (context : Context) (statement : TheoremStatement)
    (citation : CertifiedTheorem context) :
    Option (ExactCertificate (context.obligation statement)) := do
  let ⟨earlier, certificate⟩ := citation
  if hBefore : earlier.unit < statement.unit then
    if closed : earlier.hypotheses.isEmpty then
      let ⟨termEq⟩ ← matchTerm earlier.goal.term statement.goal.term
      return .theoremDecl (context.obligation earlier) certificate hBefore
        (context.assumptions_mono hBefore) (List.isEmpty_iff.mp closed) termEq
    else none
  else none

private def Context.checkRule (context : Context) (statement : TheoremStatement)
    (checked : List (CheckedTheorem context))
    (steps : List (CertifiedStep (context.obligation statement))) (facts : List FactRef) :
    Option (ExactCertificate (context.obligation statement)) := do
  let units := facts.filterMap fun
    | .theoremDecl unit => some unit
    | _ => none
  let cited ← units.mapM (findCertified checked)
  let (formulas, rules) := cited.partition (·.1.hypotheses.isEmpty)
  let [⟨earlier, certificate⟩] := rules | none
  if before : earlier.unit < statement.unit then
    let ⟨termEq⟩ ← matchTerm earlier.goal.term statement.goal.term
    let checkPremise (hypothesis : LocalHypothesis) :
        Option (ExactCertificate ((context.obligation statement).withGoal hypothesis.proposition)) := by
      let target := { statement with goal := hypothesis.proposition }
      change Option (ExactCertificate (context.obligation target))
      exact (facts.findSome? ((context.obligation target).checkFact steps)).orElse fun _ =>
        formulas.findSome? (context.checkTheorem target)
    if covered : earlier.hypotheses.all (fun hypothesis => (checkPremise hypothesis).isSome) then
      return .applyRule (context.obligation earlier) certificate before
        (context.assumptions_mono before)
        (fun hypothesis member =>
          (checkPremise hypothesis).get (List.all_eq_true.mp covered hypothesis member))
        termEq
    else none
  else none

/-- Check obligations in declaration order and proof steps in proof order.
A multi-fact leaf can apply one certified rule with explicitly cited premises. -/
public def Context.checkExact (context : Context) :
    List ((obligation : Obligation) × Option (ExactCertificate obligation)) := Id.run do
  let mut checked : List (CheckedTheorem context) := []
  for statement in context.statements do
    let obligation := context.obligation statement
    let checkLeaf := fun goal steps facts => by
      let target := { statement with goal }
      change Option (ExactCertificate (context.obligation target))
      exact match facts with
        | [.theoremDecl unit] => do
          context.checkTheorem target (← findCertified checked unit)
        | [fact] => (context.obligation target).checkFact steps fact
        | _ :: _ :: _ => context.checkRule target checked steps facts
        | [] => none
    let certificate := obligation.checkProof checkLeaf obligation.goal [] obligation.proof
    checked := ⟨statement, certificate⟩ :: checked
  return checked.reverse.map fun ⟨statement, certificate⟩ =>
    ⟨context.obligation statement, certificate⟩

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd
