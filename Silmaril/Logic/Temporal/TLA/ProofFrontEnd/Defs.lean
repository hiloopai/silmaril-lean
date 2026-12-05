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

/-- The status of a source proof leaf after scope checking. `defs` lists the
source units of the operator definitions named by `DEF`, in citation order. -/
inductive Unresolved where
  | missing
  | omitted
  | obvious
  | byFacts (only : Bool) (facts : List FactRef) (defs : List Nat := [])
  deriving DecidableEq, Repr

/-- A cited fact's formula and, for a cited `ASSUME … PROVE` theorem, its
hypotheses in order. -/
structure CitationView (signature : DataElab.ExternalSignature) where
  conclusion : Option (Term signature)
  premises : List (Option (Term signature))

/-- The formulas a `BY` leaf can compare, lowered with every source operator
definition outside the leaf's `DEF` list kept as an external application.
Statement names and `LET` definitions still expand. A view is absent when the
kept operator cannot be an external application, for example when it takes an
operator argument. These views only restrict which facts are usable. They are
not evidence for the denoted judgment. -/
structure LeafViews where
  signature : DataElab.ExternalSignature
  goal : Option (Term signature)
  citations : List (CitationView signature)

/-- The views of a leaf without citations. -/
def LeafViews.empty : LeafViews := ⟨noPrimitives, none, []⟩

/-- A sequence of formula assertions with their own proofs, ending in a leaf.
For a sequence of assertions, the final leaf is the proof of QED. -/
inductive FormulaProof where
  | leaf (status : Unresolved) (views : LeafViews)
  | step (name : StepName) (goal : Proposition) (proof rest : FormulaProof)

structure FormulaStep where
  label : Surface.Ident
  goal : Proposition
  proof : FormulaProof

def FormulaProof.conclusion : FormulaProof → Unresolved
  | .leaf status _ => status
  | .step _ _ _ rest => rest.conclusion

def FormulaProof.steps : FormulaProof → List FormulaStep
  | .leaf .. => []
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
  /-- `DEF` must name a source operator definition declared before the citing theorem. -/
  | definitionNotInScope (unit : Nat) (name : Surface.Ident)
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

/-- A source operator definition: its name, source unit and projected unit. -/
private structure SourceDefinition where
  name : Option Ident
  unit : Nat
  projected : Nat

/-- Project expressions to nullary definitions for the existing resolver and lowerer.
Local hypotheses and step goals get fresh private-to-the-projection names. -/
private def project (source : Surface.Module) :
    Except Diagnostic (Surface.Module × List StatementPlan × List SourceDefinition) := do
  unless source.extendsModules.isEmpty do throw .imports
  let mut projected := #[]
  let mut plans := []
  let mut definitions := []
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
      | .definition (.operator _ head _) =>
        let name := match head with
          | .ident name _ => some name
          | _ => none
        definitions := ⟨name, index, projected.size⟩ :: definitions
        projected := projected.push unit
        continue
      | .constants _ | .variables _ =>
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
  return ({ source with units := projected.toList }, plans.reverse, definitions.reverse)

/-- A fact citation with the projected units of its formula and, for a theorem,
its hypotheses. -/
private abbrev CitedFact := FactRef × Nat × List Nat

private def resolveLeaf (unit : Nat) (name : Option Ident) (hypotheses : List (Nat × Option Ident))
    (known : List (Ident × CitedFact)) (definitions : List (Ident × Nat × Nat))
    (views : List Nat → List (Nat × List Nat) → LeafViews) (visible : List (StepName × Nat)) :
    Option Proof → Except Diagnostic (Unresolved × LeafViews)
  | none => pure (.missing, .empty)
  | some .omitted => pure (.omitted, .empty)
  | some .obvious => pure (.obvious, .empty)
  | some (.steps ..) => throw (.unsupportedProof unit)
  | some (.byFacts only citations) => do
    if citations.facts.isEmpty then throw (.unsupportedCitation unit)
    let facts : List CitedFact ← citations.facts.mapM fun
      | .expr (.ref (.operator (.ident cited)) [] []) =>
        match known.lookup cited with
        | some fact => pure fact
        | none => throw (.factNotInScope unit cited)
      | .expr (.ref (.operator (.ident owner)) [] [.named (.ident label) []]) =>
        match hypotheses.find? (·.2 == some label) with
        | some (index, _) =>
          if name == some owner then pure (.hypothesis label, index, [])
          else throw (.hypothesisNotInScope unit owner label)
        | none => throw (.hypothesisNotInScope unit owner label)
      | .expr (.ref (.step ⟨.explicit citedLevel, label⟩) [] []) =>
        let cited : StepName := ⟨citedLevel, label⟩
        match visible.lookup cited with
        | some index => pure (.step cited, index, [])
        | none => throw (.stepNotInScope unit citedLevel label)
      | _ => throw (.unsupportedCitation unit)
    -- Only operator definitions declared before this theorem can be unfolded.
    -- Formals, LET definitions, labels and statement names are not in this list.
    let defs ← citations.defs.mapM fun
      | .expr (.ref (.operator (.ident cited)) [] []) =>
        match definitions.lookup cited with
        | some (sourceUnit, projected) => pure (sourceUnit, projected)
        | none => throw (.definitionNotInScope unit cited)
      | _ => throw (.unsupportedCitation unit)
    let defs := defs.eraseDups
    return (.byFacts only (facts.map (·.1)) (defs.map (·.1)),
      views (defs.map (·.2)) (facts.map (·.2)))

private def lower (registry : CheckedRegistry) (levels : Levels.CheckedLevels)
    (maxDepth index : Nat) : Except Diagnostic Proposition := do
  let site : Site := ⟨registry.root, [.unit index]⟩
  let id := BindingId.declared site
  let some level := levels.operatorAt id | throw (.missingLevel site)
  unless level.result.floor = .constant do throw (.expectedConstant site level.result.floor)
  (DataElab.lowerDefinition registry noPrimitives maxDepth id).mapError .lowering

/-- Views of a leaf's goal and citations. Every source operator definition is
admitted as an external declaration at its arity, and the ones outside `defs`
are kept folded. -/
private def leafViews (registry : CheckedRegistry) (maxDepth : Nat) (definitions : List Nat)
    (goal : Nat) (defs : List Nat) (cited : List (Nat × List Nat)) : LeafViews :=
  let id := fun (index : Nat) => BindingId.declared ⟨registry.root, [.unit index]⟩
  let foldable := definitions.map id
  let signature : DataElab.ExternalSignature := fun target =>
    if foldable.contains target then
      (registry.findBinding target).map (·.slots.length)
    else none
  let kept := fun target => foldable.contains target && !(defs.map id).contains target
  let view := fun (index : Nat) =>
    ((DataElab.lowerDefinitionKeeping registry signature maxDepth kept (id index)).toOption.map
      (·.term) : Option (Term signature))
  ⟨signature, view goal, cited.map fun (conclusion, premises) =>
    ⟨view conclusion, premises.map view⟩⟩

private def resolveProof (lowerGoal : Nat → Except Diagnostic Proposition)
    (scopeLeaf : Nat → List (StepName × Nat) → Option Proof →
      Except Diagnostic (Unresolved × LeafViews))
    (goal : Nat) (visible : List (StepName × Nat)) : ProofPlan → Except Diagnostic FormulaProof
  | .leaf source => do
    let (status, views) ← scopeLeaf goal visible source
    return .leaf status views
  | .step name index proof rest => do
    let asserted ← lowerGoal index
    let child ← resolveProof lowerGoal scopeLeaf index visible proof
    let tail ← resolveProof lowerGoal scopeLeaf goal ((name, index) :: visible) rest
    return .step name asserted child tail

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
  let (projected, plans, definitions) ← project parsed
  if plans.any (fun plan => match plan.kind with
      | .theoremDecl (.step ..) => true
      | _ => false) then
    checkLevelSpellings source
  let registry ← (Resolution.resolveWith .levelSyntax
    [(parsed.name, .parsed projected [])] parsed.name).mapError .resolution
  let levels ← (Levels.check registry).mapError .levels
  let views := leafViews registry maxDepth (definitions.map (·.projected))
  let mut known := []
  let mut assumptions := []
  let mut theorems := []
  for plan in plans do
    if let some name := plan.name then
      if !plan.hypotheses.isEmpty &&
          ((registry.moduleAt parsed.name).bind (·.bindingAt (.ident name))).isSome then
        throw (.nameConflict plan.unit name)
    let goal ← lower registry levels maxDepth plan.goal
    let fact : CitedFact ← match plan.kind with
      | .assumption =>
        assumptions := ⟨plan.unit, plan.name, goal⟩ :: assumptions
        pure (.assumption plan.unit, plan.goal, [])
      | .theoremDecl proof =>
        let hypotheses ← plan.hypotheses.mapM fun (index, label) => do
          return ⟨label, ← lower registry levels maxDepth index⟩
        let inScope := definitions.filterMap fun definition => do
          let name ← definition.name
          if definition.unit < plan.unit then some (name, definition.unit, definition.projected)
          else none
        let proof ← resolveProof (lower registry levels maxDepth)
          (fun goal => resolveLeaf plan.unit plan.name plan.hypotheses known inScope (views goal))
          plan.goal [] proof
        theorems := ⟨plan.unit, plan.name, hypotheses, goal, proof⟩ :: theorems
        pure (.theoremDecl plan.unit, plan.goal, plan.hypotheses.map (·.1))
    if let some name := plan.name then
      known := (name, fact) :: known
  return ⟨assumptions.reverse, theorems.reverse⟩

private def matchQuantifier : (left right : Surface.Quantifier) → Option (PLift (left = right))
  | .exists, .exists | .forall, .forall => some ⟨rfl⟩
  | _, _ => none

private def matchJunction : (left right : Surface.Junction) → Option (PLift (left = right))
  | .conjunction, .conjunction | .disjunction, .disjunction => some ⟨rfl⟩
  | _, _ => none

mutual
/-- Compare a fragment of expanded expressions. Every successful match
contains an equality of the actual terms. Witness slots are compared exactly,
so bound occurrences must refer to the same binder. -/
private def matchTerm {signature : DataElab.ExternalSignature} :
    (left right : Term signature) → Option (PLift (left = right))
  | .rigid x, .rigid y => if h : x = y then some ⟨congrArg Term.rigid h⟩ else none
  | .witness x, .witness y => if h : x = y then some ⟨congrArg Term.witness h⟩ else none
  | .numeral x, .numeral y => if h : x = y then some ⟨congrArg Term.numeral h⟩ else none
  | .boolean x, .boolean y => if h : x = y then some ⟨congrArg Term.boolean h⟩ else none
  | .booleanSet, .booleanSet => some ⟨rfl⟩
  | .eq n l r, .eq m l' r' => do
    if hn : n = m then
      let ⟨hl⟩ ← matchTerm l l'
      let ⟨hr⟩ ← matchTerm r r'
      return ⟨by subst hn hl hr; rfl⟩
    else none
  | .mem n l r, .mem m l' r' => do
    if hn : n = m then
      let ⟨hl⟩ ← matchTerm l l'
      let ⟨hr⟩ ← matchTerm r r'
      return ⟨by subst hn hl hr; rfl⟩
    else none
  | .not x, .not y => do
    let ⟨h⟩ ← matchTerm x y
    return ⟨by subst h; rfl⟩
  | .logic op l r, .logic op' l' r' => do
    if hop : op = op' then
      let ⟨hl⟩ ← matchTerm l l'
      let ⟨hr⟩ ← matchTerm r r'
      return ⟨by subst hop hl hr; rfl⟩
    else none
  | .junction kind xs, .junction kind' ys => do
    let ⟨hk⟩ ← matchJunction kind kind'
    let ⟨h⟩ ← matchTerms xs ys
    return ⟨by subst hk h; rfl⟩
  | .enum xs, .enum ys => do
    let ⟨h⟩ ← matchTerms xs ys
    return ⟨by subst h; rfl⟩
  | .quant kind slot bound body, .quant kind' slot' bound' body' => do
    let ⟨hk⟩ ← matchQuantifier kind kind'
    if hs : slot = slot' then
      let ⟨hb⟩ ← matchBound bound bound'
      let ⟨h⟩ ← matchTerm body body'
      return ⟨by subst hk hs hb h; rfl⟩
    else none
  | .external id arity _ args, .external id' arity' _ args' => do
    if hid : id = id' then
      if ha : arity = arity' then
        let ⟨h⟩ ← matchTerms args args'
        return ⟨by subst hid ha h; rfl⟩
      else none
    else none
  | _, _ => none

private def matchBound {signature : DataElab.ExternalSignature} :
    (left right : Option (Term signature)) → Option (PLift (left = right))
  | none, none => some ⟨rfl⟩
  | some x, some y => do
    let ⟨h⟩ ← matchTerm x y
    return ⟨by subst h; rfl⟩
  | _, _ => none

private def matchTerms {signature : DataElab.ExternalSignature} :
    (left right : List (Term signature)) → Option (PLift (left = right))
  | [], [] => some ⟨rfl⟩
  | x :: xs, y :: ys => do
    let ⟨h⟩ ← matchTerm x y
    let ⟨t⟩ ← matchTerms xs ys
    return ⟨by subst h t; rfl⟩
  | _, _ => none
end

/-- Two present views with the same folded syntax. -/
private def LeafViews.agree (views : LeafViews) :
    Option (Term views.signature) → Option (Term views.signature) → Bool
  | some left, some right => (matchTerm left right).isSome
  | _, _ => false

private def LeafViews.conclusion (views : LeafViews) (index : Nat) : Option (Term views.signature) :=
  (views.citations[index]?).bind (·.conclusion)

private def LeafViews.premise (views : LeafViews) (index premise : Nat) :
    Option (Term views.signature) :=
  ((views.citations[index]?).bind (·.premises[premise]?)).join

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
      LeafViews → Option (ExactCertificate (obligation.withGoal goal)))
    (goal : Proposition) (checked : List (CertifiedStep obligation)) :
    FormulaProof → Option (ExactCertificate (obligation.withGoal goal))
  | .leaf (.byFacts _ facts _) views => checkLeaf goal checked facts views
  | .leaf .. => none
  | .step name asserted proof rest => do
    let certificate ← obligation.checkProof checkLeaf asserted checked proof
    -- A child returns evidence for its assertion, and its local steps go out of scope.
    obligation.checkProof checkLeaf goal ((name, ⟨asserted, certificate⟩) :: checked) rest

/-- Check exact single citations of module assumptions, local hypotheses and
earlier certified steps visible in the current proof block. The cited formula
must also match the goal with only the leaf's `DEF` definitions unfolded. -/
public def Obligation.checkExact (obligation : Obligation) : Option (ExactCertificate obligation) :=
  obligation.checkProof (fun goal steps facts views => match facts with
    | [fact] =>
      if views.agree (views.conclusion 0) views.goal then
        (obligation.withGoal goal).checkFact steps fact
      else none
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
    (steps : List (CertifiedStep (context.obligation statement))) (facts : List FactRef)
    (views : LeafViews) :
    Option (ExactCertificate (context.obligation statement)) := do
  let units := facts.zipIdx.filterMap fun
    | (.theoremDecl unit, position) => some (unit, position)
    | _ => none
  let cited : List (Nat × CertifiedTheorem context) ← units.mapM fun (unit, position) => do
    return (position, ← findCertified checked unit)
  let (formulas, rules) := cited.partition (·.2.1.hypotheses.isEmpty)
  let [(position, ⟨earlier, certificate⟩)] := rules | none
  unless views.agree (views.conclusion position) views.goal do none
  if before : earlier.unit < statement.unit then
    let ⟨termEq⟩ ← matchTerm earlier.goal.term statement.goal.term
    -- A premise is usable when its folded view matches a cited fact's view.
    let checkPremise (hypothesis : LocalHypothesis) (index : Nat) :
        Option (ExactCertificate ((context.obligation statement).withGoal hypothesis.proposition)) := by
      let target := { statement with goal := hypothesis.proposition }
      change Option (ExactCertificate (context.obligation target))
      let premise := views.premise position index
      let sameHypothesis := (earlier.hypotheses[index]?).any fun listed =>
        (matchTerm listed.proposition.term hypothesis.proposition.term).isSome
      exact if sameHypothesis then
        (facts.zipIdx.findSome? fun (fact, cited) =>
          if views.agree (views.conclusion cited) premise then
            (context.obligation target).checkFact steps fact
          else none).orElse fun _ =>
        formulas.findSome? fun (cited, formula) =>
          if views.agree (views.conclusion cited) premise then context.checkTheorem target formula
          else none
      else none
    let search := fun (hypothesis : LocalHypothesis) =>
      (List.range earlier.hypotheses.length).findSome? (checkPremise hypothesis)
    if covered : earlier.hypotheses.all (fun hypothesis => (search hypothesis).isSome) then
      return .applyRule (context.obligation earlier) certificate before
        (context.assumptions_mono before)
        (fun hypothesis member =>
          (search hypothesis).get (List.all_eq_true.mp covered hypothesis member))
        termEq
    else none
  else none

/-- Check obligations in declaration order and proof steps in proof order.
A multi-fact leaf can apply one certified rule with explicitly cited premises.
Every comparison must also hold between the leaf's folded views, so a source
definition is unfolded only when the leaf names it in `DEF`. -/
public def Context.checkExact (context : Context) :
    List ((obligation : Obligation) × Option (ExactCertificate obligation)) := Id.run do
  let mut checked : List (CheckedTheorem context) := []
  for statement in context.statements do
    let obligation := context.obligation statement
    let checkLeaf := fun goal steps facts (views : LeafViews) => by
      let target := { statement with goal }
      change Option (ExactCertificate (context.obligation target))
      exact match facts with
        | [.theoremDecl unit] =>
          if views.agree (views.conclusion 0) views.goal then do
            context.checkTheorem target (← findCertified checked unit)
          else none
        | [fact] =>
          if views.agree (views.conclusion 0) views.goal then
            (context.obligation target).checkFact steps fact
          else none
        | _ :: _ :: _ => context.checkRule target checked steps facts views
        | [] => none
    let certificate := obligation.checkProof checkLeaf obligation.goal [] obligation.proof
    checked := ⟨statement, certificate⟩ :: checked
  return checked.reverse.map fun ⟨statement, certificate⟩ =>
    ⟨context.obligation statement, certificate⟩

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd
