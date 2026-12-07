module

public import Silmaril.Logic.Temporal.TLA.DataElab.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Levels.Defs
public import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Silmaril.Logic.Temporal.TLA.LeafScope.Defs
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
  /-- The step `name`: the formula of an assertion step after it. Under
  `prepareProofWith`, a named `HAVE F` step `name` also denotes its sequent
  `ASSUME F PROVE G` in its own implicit proof, and `F` after it; a named
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F` step `name` denotes the conjunction of its
  assumptions after it (`H` for one assumption). -/
  | step (name : StepName)
  /-- The assertion of the unnamed `SUFFICES` step whose formula is projected
  unit `unit`: `\A x \in S : P` for `SUFFICES ASSUME NEW x \in S PROVE P`,
  `\A x₁ \in S₁ : … \A xₖ \in Sₖ : P` for `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P`,
  `\A x \in S : H₁ => (… => (Hₖ => F))` for `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`,
  `F` for `SUFFICES F`, or the sequent `ASSUME H PROVE F` for
  `SUFFICES ASSUME H PROVE F`, where `unit` is that of `F`. It is usable only in
  that step's proof, and `ONLY` drops it. The sequent is a rule, not a formula:
  a leaf uses it only to prove `F` from a further usable fact for `H`. Under
  `prepareProofWith` it is also `F` for a named `<n>l. SUFFICES F`, and the sequent
  for a named `<n>l. SUFFICES ASSUME H₁, …, Hₖ PROVE F`, with the same scope; there
  `<n>l` also cites it, in the step's proof only. Under `prepare` it is also
  `\A x \in S : P` for a named `<n>l. SUFFICES ASSUME NEW x \in S PROVE P`, with the same scope,
  where `<n>l` cites it in the step's proof and denotes nothing usable after it
  (`Diagnostic.vacuousStepCitation`). -/
  | sufficient (unit : Nat)
  /-- The domain formula `x \in S` of `NEW x \in S` in the `SUFFICES` step
  whose formula is projected unit `unit`, or of the `TAKE x \in S` step whose
  domain formula is projected unit `unit`. It is usable in the rest of the
  block, under `ONLY` as well. For a later `NEW xᵢ \in Sᵢ` of
  `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P`, `unit` is the projected unit of its
  own domain formula; `x₁` keeps the unit of the assertion. For a `PICK x \in S : P` step,
  `unit` is the projected unit of `\E x \in S : P`. Under a lowering profile (`prepareLeafWith`), it is
  also the domain formula, projected unit `unit`, of a `NEW x \in S` hypothesis of the
  theorem whose leaf is resolved; it is usable in that leaf, under `ONLY` as well. -/
  | domain (unit : Nat)
  /-- The body `P` of the unnamed `PICK x \in S : P` step whose existential
  `\E x \in S : P` is projected unit `unit`, at the picked constant. It is
  usable in the rest of the block, except under `ONLY`. -/
  | picked (unit : Nat)
  /-- The antecedent `H` of the current goal `H => G` of the unnamed `HAVE F`
  step whose formula `F` is projected unit `unit`. It is usable only in the
  step's implicit `BY ONLY` proof of `F`. -/
  | antecedent (unit : Nat)
  /-- The formula `F` of the unnamed `HAVE F` step projected unit `unit`. It is
  usable in the rest of the block, except under `ONLY`. -/
  | had (unit : Nat)
  /-- The condition `P` of the named `CASE P` step whose condition is projected
  unit `unit`. Inside the step's proof, the step's own name cites it. As in
  tlapm, it is not usable there otherwise. -/
  | caseCondition (unit : Nat)
  /-- The named `CASE P` step whose condition is projected unit `unit`, after the
  step. It stands for `ASSUME P PROVE G`, not for a formula, so no leaf
  certifies a formula from it. A leaf whose usable facts are two such branches
  with complementary conditions proves `G` by case analysis. -/
  | branch (unit : Nat)
  /-- The assumption `H` of the unnamed `SUFFICES ASSUME H PROVE F` step whose
  conclusion `F` is projected unit `unit`. It is usable in the rest of the
  block, except under `ONLY`. -/
  | assumed (unit : Nat)
  /-- The assumption `Hᵢ`, projected unit `unit`, of an unnamed
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F` step with `k ≥ 2` ordinary assumptions, or of an unnamed
  `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` step with `k ≥ 1`. Each
  assumption has its own key, its own projected unit, so the keys of one step are
  distinct, and so are those of two steps, even with the same formulas. It is usable in
  the rest of the block and in the blocks nested in it, except under `ONLY`. No citation
  names it. `prepareProofWith` produces it for the step without `NEW`, and the one-assumption
  step without `NEW` keeps `assumed`, keyed by the unit of `F`; only `prepare` produces it for
  the step with `NEW`, and there the exact checker uses it as the local hypothesis
  `componentLabel unit`, introduced by `FormulaProof.assume`. -/
  | component (unit : Nat)
  /-- The theorem `name` imported through the named nullary INSTANCE namespaces
  `path`, outermost first, as in `I!T` or `H!K!T` (TLA+2 §7.7). Only
  `prepareWithInstances` resolves it, and only as a citation of a `BY` leaf. It
  stands for an `ASSUME … PROVE` judgment of the instantiated module, so the
  exact checker certifies nothing from it. -/
  | instanceTheorem (path : List Surface.Ident) (name : Surface.Ident)
  deriving DecidableEq, Repr

/-- The label of the local hypothesis that holds a `SUFFICES` assertion in the
step's proof. It contains a colon, so source cannot name it. -/
def sufficesLabel (unit : Nat) : Surface.Ident := s!"suffices:{unit}"

/-- The label of the local hypothesis that holds the domain formula of a
`NEW x \in S` in the rest of the block. -/
def newLabel (unit : Nat) : Surface.Ident := s!"new:{unit}"

/-- The label of the local hypothesis that holds the body of a `PICK` step at
the picked constant in the rest of the block. -/
def pickLabel (unit : Nat) : Surface.Ident := s!"pick:{unit}"

/-- The label of the local hypothesis that holds the antecedent `H` of the
goal `H => G` in the implicit proof of a `HAVE F` step. -/
def antecedentLabel (unit : Nat) : Surface.Ident := s!"antecedent:{unit}"

/-- The label of the local hypothesis that holds the formula of a `HAVE` step
in the rest of the block. -/
def haveLabel (unit : Nat) : Surface.Ident := s!"have:{unit}"

/-- The label of the local hypothesis that holds the condition of a `CASE` step
in the step's proof. -/
def caseLabel (unit : Nat) : Surface.Ident := s!"case:{unit}"

/-- The label of the local hypothesis that holds the assumption `H` of a
`SUFFICES ASSUME H PROVE F` step in the rest of the block. -/
def assumeLabel (unit : Nat) : Surface.Ident := s!"assume:{unit}"

/-- The label of the local hypothesis that holds an assumption `Hᵢ`, projected unit `unit`, of
a `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` step in the rest of the block. -/
def componentLabel (unit : Nat) : Surface.Ident := s!"component:{unit}"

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

/-- The facts and source operator definitions a `BY` or `OBVIOUS` leaf may
use. `facts` lists the leaf's own citations, followed by the facts that `USE`
made usable in its scope and that the leaf does not cite. `BY ONLY` leaves out
the second group. `defs` lists the source units of the definitions named by the
leaf's `DEF` and of those `USE … DEF` made usable, which `BY ONLY` keeps. These
are names of known facts and definitions, not new premises. -/
structure Usable where
  facts : List FactRef
  defs : List Nat
  deriving DecidableEq, Repr

/-- Nothing usable, as for a missing or `OMITTED` proof. -/
def Usable.empty : Usable := ⟨[], []⟩

/-- A sequence of formula assertions with their own proofs, ending in a leaf.
For a sequence of assertions, the final leaf is the proof of QED. -/
inductive FormulaProof where
  | leaf (status : Unresolved) (usable : Usable) (views : LeafViews)
  | step (name : StepName) (goal : Proposition) (proof rest : FormulaProof)
  /-- `WITNESS e \in S` on the current goal `\E x \in S : P`. `domain` is the
  implicit `OBVIOUS` proof of `membership`, which is `e \in S`, from the usable
  facts. `shape` holds the folded current goal and membership, which must have
  the same domain. The rest of the block proves `instantiated`, the instance of
  `P` at `e`. -/
  | witness (membership : Proposition) (domain : FormulaProof) (shape : LeafViews)
      (instantiated : Proposition) (rest : FormulaProof)
  /-- `SUFFICES ASSUME NEW x \in S PROVE P` with projected unit `unit`, unnamed or named
  (the name changes only which citations resolve, not the obligations).
  `justification` proves the current goal with `sufficient`, which is
  `\A x \in S : P`, as a further hypothesis. The rest of the block proves
  `reduced`, which is `P` with a fresh constant for `x`, with `membership`, the
  domain formula for that constant, as a further hypothesis. -/
  | suffices (sufficient : Proposition) (justification : FormulaProof)
      (membership reduced : Proposition) (unit : Nat) (rest : FormulaProof)
  /-- A further `NEW xᵢ \in Sᵢ`, `i ≥ 2`, of an unnamed
  `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P`, with projected unit `unit` for
  `membership`, the domain formula of a fresh constant for `xᵢ`. The current goal is the previous
  declaration's `reduced`, `\A xᵢ \in Sᵢ : …` at the earlier constants. The rest of the block
  proves `reduced`, which is its body with that constant for `xᵢ`, with `membership` as a further
  hypothesis. Only the projection of such a step produces it, directly after its `suffices`. -/
  | declare (membership reduced : Proposition) (unit : Nat) (rest : FormulaProof)
  /-- An assumption `Hᵢ` of an unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`, with
  projected unit `unit` for `premise`, which is `Hᵢ` at the fresh constant for `x`. The current
  goal is `Hᵢ => (Hᵢ₊₁ => … => F)` at that constant. The rest of the block proves `reduced`,
  which is `Hᵢ₊₁ => … => F` (`F` for the last assumption), with `premise` as a further
  hypothesis (`FactRef.component unit`). Only the projection of such a step produces it, after
  its `suffices` and the earlier assumptions. -/
  | assume (premise reduced : Proposition) (unit : Nat) (rest : FormulaProof)
  /-- `TAKE x \in S` on the current goal `\A y \in T : P`, with projected unit
  `unit` for `membership`, the domain formula of a fresh constant for `x`.
  `shape` holds the folded current goal and membership, which must have the
  same domain. The rest of the block proves `reduced`, which is `P` with that
  constant for `y`, with `membership` as a further hypothesis. -/
  | take (membership : Proposition) (shape : LeafViews) (reduced : Proposition) (unit : Nat)
      (rest : FormulaProof)
  /-- `PICK x \in S : P` with projected unit `unit` for `existential`, which is
  `\E x \in S : P`. `justification` proves `existential` in the current
  context. The rest of the block proves the unchanged current goal with
  `membership`, the domain formula of a fresh constant for `x`, and
  `instantiated`, which is `P` with that constant for `x`, as further
  hypotheses. -/
  | pick (existential : Proposition) (justification : FormulaProof)
      (membership instantiated : Proposition) (unit : Nat) (rest : FormulaProof)
  /-- `HAVE F` on the current goal `H => G`, with projected unit `unit` for
  `fact`, which is `F`. `justification` is the implicit `BY ONLY` proof of
  `fact` with `antecedent`, which is `H`, as a further hypothesis. The rest of
  the block proves `reduced`, which is `G`, with `fact` as a further
  hypothesis. -/
  | «have» (antecedent fact : Proposition) (justification : FormulaProof)
      (reduced : Proposition) (unit : Nat) (rest : FormulaProof)
  /-- A named `CASE P` step on the current goal `G`, with projected unit `unit`
  for `condition`, which is `P`. `proof` proves `G` with `condition` as a
  further hypothesis. The rest of the block proves `G` in the unchanged
  context. -/
  | caseOf (condition : Proposition) (unit : Nat) (proof rest : FormulaProof)
  /-- `SUFFICES F` for a formula `F`, with projected unit `unit` for `formula`,
  which is `F`. `justification` proves the current goal with `formula` as a
  further hypothesis. The rest of the block proves `formula` in the unchanged
  context. -/
  | sufficesFormula (formula : Proposition) (justification : FormulaProof) (unit : Nat)
      (rest : FormulaProof)
  /-- `SUFFICES ASSUME H PROVE F` for formulas `H` and `F`, with projected unit
  `unit` for `conclusion`, which is `F`. `justification` proves the current goal,
  and may apply the sequent to prove `F` from `H`. The rest of the block proves
  `conclusion` with `premise`, which is `H`, as a further hypothesis. -/
  | sufficesSequent (premise conclusion : Proposition) (justification : FormulaProof)
      (unit : Nat) (rest : FormulaProof)

structure FormulaStep where
  label : Surface.Ident
  goal : Proposition
  proof : FormulaProof

def FormulaProof.conclusion : FormulaProof → Unresolved
  | .leaf status _ _ => status
  | .step _ _ _ rest | .witness _ _ _ _ rest | .suffices _ _ _ _ _ rest | .take _ _ _ _ rest
  | .declare _ _ _ rest | .assume _ _ _ rest | .pick _ _ _ _ _ rest | .have _ _ _ _ _ rest
  | .caseOf _ _ _ rest | .sufficesFormula _ _ _ rest | .sufficesSequent _ _ _ _ rest =>
    rest.conclusion

/-- What the flat proof leaf or the QED leaf may use. -/
def FormulaProof.usable : FormulaProof → Usable
  | .leaf _ usable _ => usable
  | .step _ _ _ rest | .witness _ _ _ _ rest | .suffices _ _ _ _ _ rest | .take _ _ _ _ rest
  | .declare _ _ _ rest | .assume _ _ _ rest | .pick _ _ _ _ _ rest | .have _ _ _ _ _ rest
  | .caseOf _ _ _ rest | .sufficesFormula _ _ _ rest | .sufficesSequent _ _ _ _ rest =>
    rest.usable

def FormulaProof.steps : FormulaProof → List FormulaStep
  | .leaf .. => []
  | .step name goal proof rest => ⟨name.label, goal, proof⟩ :: rest.steps
  | .witness _ _ _ _ rest | .suffices _ _ _ _ _ rest | .take _ _ _ _ rest
  | .declare _ _ _ rest | .assume _ _ _ rest | .pick _ _ _ _ _ rest | .have _ _ _ _ _ rest
  | .caseOf _ _ _ rest | .sufficesFormula _ _ _ rest | .sufficesSequent _ _ _ _ rest => rest.steps

/-- The flat proof leaf or the QED leaf of this assertion. -/
def FormulaStep.sourceProof (step : FormulaStep) : Unresolved :=
  step.proof.conclusion

/-- What the flat proof leaf or the QED leaf of this assertion may use. -/
def FormulaStep.usable (step : FormulaStep) : Usable :=
  step.proof.usable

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

/-- What the flat proof leaf or the QED leaf of this theorem may use. -/
def Obligation.usable (obligation : Obligation) : Usable :=
  obligation.proof.usable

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

/-- The same module context with other local hypotheses and another goal. -/
def Obligation.withContext (obligation : Obligation) (hypotheses : List LocalHypothesis)
    (goal : Proposition) : Obligation :=
  ⟨{ obligation.toTheoremStatement with hypotheses, goal }, obligation.moduleAssumptions⟩

@[simp] theorem Obligation.withContext_assumptions (obligation : Obligation)
    (hypotheses : List LocalHypothesis) (goal : Proposition) :
    (obligation.withContext hypotheses goal).assumptions = obligation.assumptions := by
  rfl

@[simp] theorem Obligation.withContext_hypotheses (obligation : Obligation)
    (hypotheses : List LocalHypothesis) (goal : Proposition) :
    (obligation.withContext hypotheses goal).hypotheses = hypotheses := by
  rfl

@[simp] theorem Obligation.withContext_goal (obligation : Obligation)
    (hypotheses : List LocalHypothesis) (goal : Proposition) :
    (obligation.withContext hypotheses goal).goal = goal := by
  rfl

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

/-! ### Witness instantiation

`WITNESS e \in S` (TLA+2 §7.5.6) replaces a goal `\E x \in S : P` with the
instance of `P` at `e`. The instance is lowered separately, so its binder slots
need not be the goal's. `instantiatesAt` checks that the instance
evaluates like the body with the goal's slot set to the value of `e`. It covers
a small fragment, and `e` must be witness-free. -/

/-- Both junctions are conjunctions or both are disjunctions. -/
@[expose] def sameJunction : Surface.Junction → Surface.Junction → Bool
  | .conjunction, .conjunction | .disjunction, .disjunction => true
  | _, _ => false

/-- Both quantifiers are existential or both are universal. -/
@[expose] def sameQuantifier : Surface.Quantifier → Surface.Quantifier → Bool
  | .exists, .exists | .forall, .forall => true
  | _, _ => false

mutual
/-- The same witness-free term built from rigid declarations, numerals,
Booleans, `BOOLEAN`, equality, membership, negation, binary connectives,
junction lists and set enumerations. -/
@[expose] def closedMatch {signature : DataElab.ExternalSignature} :
    (left right : Term signature) → Bool
  | .rigid x, .rigid y => decide (x = y)
  | .numeral x, .numeral y => decide (x = y)
  | .boolean x, .boolean y => x == y
  | .booleanSet, .booleanSet => true
  | .eq n l r, .eq m l' r' => n == m && closedMatch l l' && closedMatch r r'
  | .mem n l r, .mem m l' r' => n == m && closedMatch l l' && closedMatch r r'
  | .not x, .not y => closedMatch x y
  | .logic op l r, .logic op' l' r' => decide (op = op') && closedMatch l l' && closedMatch r r'
  | .junction kind xs, .junction kind' ys => sameJunction kind kind' && closedMatchList xs ys
  | .enum xs, .enum ys => closedMatchList xs ys
  | _, _ => false

@[expose] def closedMatchList {signature : DataElab.ExternalSignature} :
    (left right : List (Term signature)) → Bool
  | [], [] => true
  | x :: xs, y :: ys => closedMatch x y && closedMatchList xs ys
  | _, _ => false
end

mutual
/-- `instantiated` is `body` with `element` for the witness `slot`. `pairs` relates
the instance's binder slots to the body's, newest first. A body binder cannot
reuse `slot`, and each occurrence of `slot` must be `element` itself. The
fragment is that of `closedMatch` with witnesses and bounded or unbounded
`\A`/`\E`. -/
@[expose] def instantiates {signature : DataElab.ExternalSignature} (slot : Nat)
    (element : Term signature) (pairs : List (Nat × Nat))
    (instantiated body : Term signature) : Bool :=
  match body, instantiated with
  | .witness b, inst =>
    if b = slot then closedMatch inst element
    else match inst with
      | .witness a => (pairs.find? (·.2 == b)).any (·.1 == a)
      | _ => false
  | .rigid y, .rigid x => decide (x = y)
  | .numeral y, .numeral x => decide (x = y)
  | .boolean y, .boolean x => x == y
  | .booleanSet, .booleanSet => true
  | .eq m l' r', .eq n l r =>
    n == m && instantiates slot element pairs l l' && instantiates slot element pairs r r'
  | .mem m l' r', .mem n l r =>
    n == m && instantiates slot element pairs l l' && instantiates slot element pairs r r'
  | .not y, .not x => instantiates slot element pairs x y
  | .logic op' l' r', .logic op l r =>
    decide (op = op') && instantiates slot element pairs l l' &&
      instantiates slot element pairs r r'
  | .junction kind' ys, .junction kind xs =>
    sameJunction kind kind' && instantiatesList slot element pairs xs ys
  | .enum ys, .enum xs => instantiatesList slot element pairs xs ys
  | .quant kind' b bound' body', .quant kind a bound inner =>
    sameQuantifier kind kind' && b != slot &&
      instantiatesBound slot element pairs bound bound' &&
      instantiates slot element
        ((a, b) :: pairs.filter (fun pair => pair.1 != a && pair.2 != b)) inner body'
  | _, _ => false

@[expose] def instantiatesList {signature : DataElab.ExternalSignature} (slot : Nat)
    (element : Term signature) (pairs : List (Nat × Nat)) :
    (instances bodies : List (Term signature)) → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    instantiates slot element pairs x y && instantiatesList slot element pairs xs ys
  | _, _ => false

@[expose] def instantiatesBound {signature : DataElab.ExternalSignature} (slot : Nat)
    (element : Term signature) (pairs : List (Nat × Nat)) :
    (instantiated body : Option (Term signature)) → Bool
  | none, none => true
  | some x, some y => instantiates slot element pairs x y
  | _, _ => false
end

/-- `instantiated` is `body` with the witness-free `element` for `slot`. -/
@[expose] def instantiatesAt {signature : DataElab.ExternalSignature} (slot : Nat)
    (element instantiated body : Term signature) : Bool :=
  closedMatch element element && instantiates slot element [] instantiated body

/-! ### Fresh constants

`SUFFICES ASSUME NEW x \in S PROVE P` (TLA+2 §7.4.4) declares `x` for the rest
of the block. The checker treats `x` as an eigenvariable: a rigid declaration
that the enclosing context does not mention. `freshIn` checks this on a
fragment of expanded terms and answers `false` outside it. -/

mutual
/-- The term does not mention the rigid declaration `id`. The fragment is
declarations, witnesses, literals, prime, equality, membership, negation,
connectives, junctions, `IF`, enumerations, set filters and images, `CHOOSE`
and `\A`/`\E`. -/
@[expose] def freshIn {signature : DataElab.ExternalSignature} (id : BindingId) :
    Term signature → Bool
  | .rigid x => decide (x ≠ id)
  | .flexible _ | .witness _ | .numeral _ | .boolean _ | .booleanSet => true
  | .prime _ x | .not x => freshIn id x
  | .eq _ l r | .mem _ l r | .logic _ l r => freshIn id l && freshIn id r
  | .ite c y n => freshIn id c && freshIn id y && freshIn id n
  | .junction _ xs | .enum xs => freshInList id xs
  | .filter _ bound body | .image _ bound body => freshIn id bound && freshIn id body
  | .quant _ _ bound body | .choose _ bound body => freshInBound id bound && freshIn id body
  | _ => false

@[expose] def freshInList {signature : DataElab.ExternalSignature} (id : BindingId) :
    List (Term signature) → Bool
  | [] => true
  | x :: xs => freshIn id x && freshInList id xs

@[expose] def freshInBound {signature : DataElab.ExternalSignature} (id : BindingId) :
    Option (Term signature) → Bool
  | none => true
  | some x => freshIn id x
end

/-! ### Boolean-valued bodies

A `PICK` step turns the body `P` of its justified `\E x \in S : P` into a
hypothesis. The existential only says that `P` *holds* at some element, while a
hypothesis must evaluate to the true value. The two agree when `P` denotes a
Boolean value, which `booleanValued` checks on a fragment of expanded terms. -/

mutual
/-- The term evaluates to a Boolean value in every valuation. The fragment is
Boolean literals, equality, membership and `\A`/`\E`, closed under negation,
binary connectives and junction lists. -/
@[expose] def booleanValued {signature : DataElab.ExternalSignature} :
    Term signature → Bool
  | .boolean _ | .eq .. | .mem .. | .quant .. => true
  | .not x => booleanValued x
  | .logic _ l r => booleanValued l && booleanValued r
  | .junction _ xs => booleanValuedList xs
  | _ => false

@[expose] def booleanValuedList {signature : DataElab.ExternalSignature} :
    List (Term signature) → Bool
  | [] => true
  | x :: xs => booleanValued x && booleanValuedList xs
end

/-! ### Complementary conditions

Two `CASE` steps cover every valuation when one of their conditions is true
wherever the other is not. `Complementary` lists the syntactic pairs the
checker accepts: an equality or a membership and its negated form, and a
Boolean-valued condition and its negation. -/

/-- One of the two conditions evaluates to the true value in every valuation. -/
inductive Complementary {signature : DataElab.ExternalSignature} :
    Term signature → Term signature → Prop where
  /-- `l = r` and `l # r`, in either order. -/
  | equality (negated : Bool) (left right : Term signature) :
      Complementary (.eq negated left right) (.eq (!negated) left right)
  /-- `e \in S` and `e \notin S`, in either order. -/
  | membership (negated : Bool) (element set : Term signature) :
      Complementary (.mem negated element set) (.mem (!negated) element set)
  /-- A Boolean-valued `P` and `~P`. -/
  | negation (condition : Term signature) (boolean : booleanValued condition = true) :
      Complementary condition (.not condition)
  | symm {first second : Term signature} :
      Complementary first second → Complementary second first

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
  /-- `WITNESS e \in S` for the goal `\E x \in S : P`: certificates for the
  domain formula `e \in S` and for the instance of `P` at `e`, in the same
  context. -/
  | witness {obligation : Obligation} (membership instantiated : Proposition)
      (domainCertificate : ExactCertificate (obligation.withGoal membership))
      (instanceCertificate : ExactCertificate (obligation.withGoal instantiated))
      (slot : Nat) (element domain body : Term noPrimitives)
      (goalEq : obligation.goal.term = .quant .exists slot (some domain) body)
      (membershipEq : membership.term = .mem false element domain)
      (instantiates : instantiatesAt slot element instantiated.term body = true) :
      ExactCertificate obligation
  /-- A certificate in a context with fewer local hypotheses. -/
  | weaken {obligation : Obligation} (smaller : Obligation) (certificate : ExactCertificate smaller)
      (sameAssumptions : smaller.assumptions = obligation.assumptions)
      (fewer : smaller.hypotheses ⊆ obligation.hypotheses)
      (termEq : smaller.goal.term = obligation.goal.term) : ExactCertificate obligation
  /-- `SUFFICES ASSUME NEW x \in S PROVE P`. `justification` proves the goal from
  `sufficient`, which is `\A x \in S : P`. `reducedCertificate` proves `reduced`
  from `membership`, which is `c \in S` for a rigid declaration `c`. `reduced`
  must be `P` with `c` for `x`, and `c` must be fresh: neither the module
  assumptions, the local hypotheses nor `sufficient` mention it. -/
  | suffices {obligation : Obligation} (sufficient membership reduced : Proposition)
      (sufficientLabel domainLabel : Option Surface.Ident)
      (justification : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨sufficientLabel, sufficient⟩]) obligation.goal))
      (reducedCertificate : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨domainLabel, membership⟩]) reduced))
      (eigen : BindingId) (slot : Nat) (domain body : Term noPrimitives)
      (sufficientEq : sufficient.term = .quant .forall slot (some domain) body)
      (membershipEq : membership.term = .mem false (.rigid eigen) domain)
      (instantiates : instantiatesAt slot (.rigid eigen) reduced.term body = true)
      (freshSufficient : freshIn eigen sufficient.term = true)
      (freshAssumptions : ∀ fact ∈ obligation.assumptions, freshIn eigen fact.proposition.term = true)
      (freshHypotheses : ∀ hypothesis ∈ obligation.hypotheses,
        freshIn eigen hypothesis.proposition.term = true) :
      ExactCertificate obligation
  /-- `PICK x \in S : P`, by existential elimination. `justification` proves
  `existential`, which is `\E x \in S : P`, in the same context.
  `restCertificate` proves the goal from `membership`, which is `c \in S` for a
  rigid declaration `c`, and `instantiated`, which must be `P` with `c` for
  `x`. `c` must be fresh: neither the module assumptions, the local hypotheses,
  `existential` nor the goal mention it. `P` must be Boolean-valued, so that
  it holding at an element makes the instance true. -/
  | pick {obligation : Obligation} (existential membership instantiated : Proposition)
      (domainLabel bodyLabel : Option Surface.Ident)
      (justification : ExactCertificate (obligation.withGoal existential))
      (restCertificate : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨domainLabel, membership⟩, ⟨bodyLabel, instantiated⟩])
        obligation.goal))
      (eigen : BindingId) (slot : Nat) (domain body : Term noPrimitives)
      (existentialEq : existential.term = .quant .exists slot (some domain) body)
      (membershipEq : membership.term = .mem false (.rigid eigen) domain)
      (instantiates : instantiatesAt slot (.rigid eigen) instantiated.term body = true)
      (booleanBody : booleanValued body = true)
      (freshExistential : freshIn eigen existential.term = true)
      (freshGoal : freshIn eigen obligation.goal.term = true)
      (freshAssumptions : ∀ fact ∈ obligation.assumptions, freshIn eigen fact.proposition.term = true)
      (freshHypotheses : ∀ hypothesis ∈ obligation.hypotheses,
        freshIn eigen hypothesis.proposition.term = true) :
      ExactCertificate obligation
  /-- `HAVE F` on the goal `H => G`. `justification` proves `fact`, which is
  `F`, from `antecedent`, a separately lowered copy of `H`. `restCertificate`
  proves `reduced`, a separately lowered copy of `G`, from `fact`. Separately
  lowered copies may number their binder slots differently, so each is
  compared with its part of the goal by `instantiatesAt` at the empty set, for
  a slot that no binder of that part uses. `H` must be Boolean-valued, so that
  the implication is true when `H` is not. -/
  | «have» {obligation : Obligation} (antecedent fact reduced : Proposition)
      (antecedentLabel factLabel : Option Surface.Ident)
      (justification : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨antecedentLabel, antecedent⟩]) fact))
      (restCertificate : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨factLabel, fact⟩]) reduced))
      (slot : Nat) (left right : Term noPrimitives)
      (goalEq : obligation.goal.term = .logic .implies left right)
      (antecedentEq : instantiatesAt slot (.enum []) antecedent.term left = true)
      (reducedEq : instantiatesAt slot (.enum []) reduced.term right = true)
      (booleanAntecedent : booleanValued left = true) :
      ExactCertificate obligation
  /-- Two `CASE` steps on the goal. Each certificate proves the goal with its
  condition as a further hypothesis, and the conditions are complementary, so
  one of them holds in every valuation. Neither condition is a hypothesis of
  the obligation. -/
  | caseSplit {obligation : Obligation} (first second : Proposition)
      (firstLabel secondLabel : Option Surface.Ident)
      (firstCertificate : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨firstLabel, first⟩]) obligation.goal))
      (secondCertificate : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨secondLabel, second⟩]) obligation.goal))
      (covered : Complementary first.term second.term) :
      ExactCertificate obligation
  /-- `SUFFICES F`, a cut. `justification` proves the goal with `formula`, which
  is `F`, as a further hypothesis. `formulaCertificate` proves `formula` in the
  unchanged context, so `F` is a hypothesis of neither that certificate nor the
  obligation. -/
  | cut {obligation : Obligation} (formula : Proposition) (formulaLabel : Option Surface.Ident)
      (justification : ExactCertificate (obligation.withContext
        (obligation.hypotheses ++ [⟨formulaLabel, formula⟩]) obligation.goal))
      (formulaCertificate : ExactCertificate (obligation.withGoal formula)) :
      ExactCertificate obligation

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
  /-- The name `<level>label` of a named `SUFFICES ASSUME NEW x \in S PROVE P`, cited, `USE`d or
  hidden after the step. Pinned tlapm reads it there as `TRUE`, the conjunction of the step's
  ordinary assumptions, of which there are none. The front end has no fact for it and refuses the
  name rather than reading it as the domain formula. -/
  | vacuousStepCitation (unit level : Nat) (label : Surface.Ident)
  /-- A label outside the body of a top-level identifier operator definition, or
  inside `LET`, `LAMBDA`, `EXCEPT` or an argument of an action or temporal operator. -/
  | unsupportedLabel (unit : Nat) (label : Surface.Ident)
  /-- A label's parameters must be distinct and be exactly the identifiers bound
  between it and its containing label, or the start of the definition body. -/
  | labelParameters (unit : Nat) (label : Surface.Ident)
  /-- Labels with the same containing label, or none, need different names. -/
  | duplicateLabel (unit : Nat) (label : Surface.Ident)
  /-- `F!lab` must name a label without a containing label in the definition of
  an operator `F` declared earlier at the top level. -/
  | labelNotInScope (unit : Nat) (owner label : Surface.Ident)
  /-- `F(a, …)!lab(b, …)` must give `F` and `lab` their numbers of parameters. -/
  | selectionArity (unit : Nat) (owner label : Surface.Ident)
  /-- Chained, positional, structural and argument selectors. -/
  | unsupportedSelector (unit : Nat)
  /-- An unnamed `WITNESS e \in S` for a current goal written `\E x \in S : P`,
  with one bound identifier, is the only admitted `WITNESS` step. -/
  | unsupportedWitness (unit : Nat)
  /-- `SUFFICES ASSUME NEW x \in S PROVE P`, unnamed or named, with one bounded
  `NEW` constant and no other hypothesis, and the unnamed
  `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P` with only bounded `NEW` constants,
  and the unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` with one bounded `NEW`
  followed by ordinary formula assumptions, are the only admitted `SUFFICES ASSUME` steps with
  a `NEW` (`prepareProofWith` admits more steps without one, but no `NEW` step). -/
  | unsupportedSuffices (unit : Nat)
  /-- An unnamed `TAKE x \in S`, with one bounded identifier, on a current goal
  written `\A y \in T : P`, with one bound identifier, is the only admitted
  `TAKE` step. -/
  | unsupportedTake (unit : Nat)
  /-- An unnamed `PICK x \in S : P`, with one bounded identifier, is the only
  admitted `PICK` step. -/
  | unsupportedPick (unit : Nat)
  /-- An unnamed `HAVE F` on a current goal written `H => G` is the only
  `HAVE` step `prepare` admits; `prepareProofWith` also admits a named one on such a
  goal. -/
  | unsupportedHave (unit : Nat)
  /-- A named `CASE P` step is the only admitted `CASE` step. -/
  | unsupportedCase (unit : Nat)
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
  /-- An unnamed `USE` or `HIDE` step. It affects the rest of its block. -/
  | directive (value : Directive) (rest : ProofPlan)
  /-- An unnamed `WITNESS e \in S` step with the projected units of `e \in S`
  and of the instantiated goal, which the rest of the block proves. -/
  | witness (membership instantiated : Nat) (rest : ProofPlan)
  /-- An unnamed `SUFFICES ASSUME NEW x \in S PROVE P` step with the projected
  units of `\A x \in S : P`, of the domain formula and of the reduced goal, the
  step's proof and the rest of the block. -/
  | suffices (sufficient membership reduced : Nat) (proof rest : ProofPlan)
  /-- A named `SUFFICES ASSUME NEW x \in S PROVE P` step `name`, with the projected units of
  `suffices`. Only the projection for `prepare` produces it. -/
  | namedSuffices (name : StepName) (sufficient membership reduced : Nat) (proof rest : ProofPlan)
  /-- A further `NEW xᵢ \in Sᵢ`, `i ≥ 2`, of an unnamed
  `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P`, with the projected units of its
  domain formula and of the reduced goal, and the rest of the block. The projection reads the
  step as its `suffices` for `x₁` followed by one `declare` for each later `NEW`, in order. -/
  | declare (membership reduced : Nat) (rest : ProofPlan)
  /-- An assumption `Hᵢ` of an unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`, with the
  projected units of `Hᵢ` at the step's constant (the key of its fact, `FactRef.component`) and
  of the reduced goal `Hᵢ₊₁ => … => F`, and the rest of the block. The projection reads the step
  as its `suffices` for `x`, on the assertion `\A x \in S : H₁ => (… => (Hₖ => F))`, followed by
  one `assume` for each assumption, in order. Only the projection for `prepare` produces it. -/
  | assume (premise reduced : Nat) (rest : ProofPlan)
  /-- An unnamed `TAKE x \in S` step with the projected units of the domain
  formula and of the reduced goal, and the rest of the block. -/
  | take (membership reduced : Nat) (rest : ProofPlan)
  /-- An unnamed `PICK x \in S : P` step with the projected units of
  `\E x \in S : P`, of the domain formula and of the instance of `P` at the
  picked constant, the step's proof and the rest of the block. -/
  | pick (existential membership instantiated : Nat) (proof rest : ProofPlan)
  /-- An unnamed `HAVE F` step with the projected units of the antecedent `H`
  of the current goal `H => G`, of `F` and of `G`, and the rest of the block. -/
  | «have» (antecedent fact reduced : Nat) (rest : ProofPlan)
  /-- A named `HAVE F` step `name`, with the same projected units as `have`. Only the
  projection for `prepareProofWith` produces it. -/
  | namedHave (name : StepName) (antecedent fact reduced : Nat) (rest : ProofPlan)
  /-- A named `CASE P` step with the projected unit of `P`, the step's proof of
  the current goal and the rest of the block. -/
  | caseOf (name : StepName) (condition : Nat) (proof rest : ProofPlan)
  /-- An unnamed `SUFFICES F` step for a formula `F` with the projected unit of
  `F`, the step's proof of the current goal and the rest of the block. -/
  | sufficesFormula (formula : Nat) (proof rest : ProofPlan)
  /-- An unnamed `SUFFICES ASSUME H PROVE F` step for formulas `H` and `F` with
  the projected units of `H` and `F`, the step's proof of the current goal and
  the rest of the block. -/
  | sufficesSequent (premise conclusion : Nat) (proof rest : ProofPlan)
  /-- An unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` step with `k ≥ 2` ordinary formula
  assumptions, with the projected units of each `Hᵢ` (each the key of its own fact in the rest of
  the block, `FactRef.component`) and of `F`, the step's proof of the current goal and the rest
  of the block. Only the projection for `prepareProofWith` produces it. -/
  | sufficesComponents (premises : List Nat) (conclusion : Nat) (proof rest : ProofPlan)
  /-- A named `SUFFICES F` step `name` for a formula `F`, with the same projected unit, proof
  and rest as `sufficesFormula`. Only the projection for `prepareProofWith` produces it. -/
  | namedSufficesFormula (name : StepName) (formula : Nat) (proof rest : ProofPlan)
  /-- A named `SUFFICES ASSUME H₁, …, Hₖ PROVE F` step `name` with ordinary formula assumptions,
  with the projected units of each `Hᵢ` and of `F`, the unit of the formula the name denotes in
  the rest of the block (`H` itself for one assumption, otherwise the projected conjunction
  `/\ H₁ … /\ Hₖ`, which is never lowered), the step's proof of the current goal and the rest
  of the block. Only the projection for `prepareProofWith` produces it. -/
  | namedSufficesSequent (name : StepName) (premises : List Nat) (conclusion denoted : Nat)
      (proof rest : ProofPlan)

private structure StatementPlan where
  unit : Nat
  kind : StatementKind ProofPlan
  name : Option Ident
  goal : Nat
  hypotheses : List (Nat × Option Ident)
  /-- The projected units of the domain formulas of the statement's own `NEW c \in S`
  declarations. Only a lowering profile (`prepareLeafWith`) admits them. -/
  domains : List Nat := []

/-- A hypothesis of a theorem's `ASSUME` list, as projected. -/
private inductive ProjectedHypothesis where
  | fact (label : Option Ident) (body : Expr)
  /-- `NEW c \in S`, admitted only for the theorem a lowering profile reads. -/
  | domain (constant : Ident) (domain : Expr)

/-- A generated identifier containing a colon cannot be named by the parser. -/
private def expressionUnit (index : Nat) (name : Option Ident) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident (name.getD s!"proof:{index}") []) body)

/-! ### Labelled subexpressions

TLA+2 §6.1: `F(A)!lab(B)` names the expression labelled `lab(x) :: e` in the
definition of `F(p)`, with `A` substituted for `p` and `B` for `x`. The
projection adds, after `F`, a generated definition `F!lab(p, x) == e`, whose
name contains `!` and so cannot be written in source. A selection becomes a
call of that definition. The resolver then resolves the actuals in the
caller's scope, and the lowerer substitutes them by binding identity. Labels
are otherwise transparent, so they are removed from the body of `F`. -/

/-- An outermost label of a top-level operator definition. -/
private structure LabelDef where
  owner : Ident
  name : Ident
  ownerArity : Nat
  parameters : List Ident

private def LabelDef.generated (label : LabelDef) : Ident := s!"{label.owner}!{label.name}"

/-- Where a label may appear. `bound` lists the identifiers bound since the
containing label, or since the start of the definition body. -/
private structure LabelPosition where
  admitted : Bool
  outermost : Bool := true
  bound : List Ident := []

/-- The names of the labels with the current containing label, and the
outermost labels found so far, newest first, with their parameters and bodies. -/
private abbrev LabelM := StateT (List Ident × List (Ident × List Ident × Expr)) (Except Diagnostic)

private instance : Inhabited (LabelM Expr) := ⟨pure .oldValue⟩

private def boundNames : BoundNames → List Ident
  | .names names | .tuple names => names

private def patternNames : BoundPattern → List Ident
  | .ident name => [name]
  | .tuple names => names

/-- Remove labels and rewrite selections. A label is admitted only where
`position.admitted` holds; arguments of action and temporal operators, `LET`,
`LAMBDA` and `EXCEPT` updates turn it off. -/
private partial def rewriteLabels (unit : Nat) (labels : List LabelDef)
    (position : LabelPosition) (expr : Expr) : LabelM Expr := do
  let go := rewriteLabels unit labels position
  let closed := rewriteLabels unit labels { position with admitted := false }
  let under (names : List Ident) :=
    rewriteLabels unit labels { position with bound := position.bound ++ names }
  let arg : OpArg → LabelM OpArg
    | .expr value => return .expr (← go value)
    | .lambda parameters body => return .lambda parameters (← closed body)
    | .symbolic op => return .symbolic op
  let bounds (groups : List Bound) : LabelM (List Bound) :=
    groups.mapM fun group => return { group with domain := ← go group.domain }
  let definition : Definition → LabelM Definition
    | .operator visibility head body => return .operator visibility head (← closed body)
    | .function visibility name groups body => do
      let groups ← groups.mapM fun group => return { group with domain := ← closed group.domain }
      return .function visibility name groups (← closed body)
    | other => return other
  match expr with
  | .ref (.operator name) args selectors => do
    let args ← args.mapM arg
    match name, selectors with
    | _, [] => return .ref (.operator name) args []
    | .ident owner, [.named (.ident label) labelArgs] =>
      let some selected := labels.find? (fun l => l.owner == owner && l.name == label)
        | throw (.labelNotInScope unit owner label)
      unless args.length == selected.ownerArity &&
          labelArgs.length == selected.parameters.length do
        throw (.selectionArity unit owner label)
      return .ref (.operator (.ident selected.generated)) (args ++ (← labelArgs.mapM arg)) []
    | _, _ => throw (.unsupportedSelector unit)
  | .ref .. | .literal _ | .oldValue => return expr
  | .prefix op value =>
    match op with
    | .enabled | .unchanged | .always | .eventually => return .prefix op (← closed value)
    | _ => return .prefix op (← go value)
  | .infix op left right =>
    match op with
    | .compose | .leadsTo | .guarantees => return .infix op (← closed left) (← closed right)
    | .symbol _ => return .infix op (← go left) (← go right)
  | .postfix op value =>
    match op with
    | .prime => return .postfix op (← closed value)
    | .symbol _ => return .postfix op (← go value)
  | .cartesian factors => return .cartesian (← factors.mapM go)
  | .junction kind items => return .junction kind (← items.mapM go)
  | .ifThenElse condition yes no => return .ifThenElse (← go condition) (← go yes) (← go no)
  | .cases arms other =>
    return .cases (← arms.mapM fun arm => return ⟨← go arm.condition, ← go arm.result⟩)
      (← other.mapM go)
  | .letIn declarations body =>
    let declarations ← declarations.mapM fun
      | .definition value => return .definition (← definition value)
      | other => return other
    return .letIn declarations (← closed body)
  | .rigidQuant quantifier (.unbounded names) body =>
    return .rigidQuant quantifier (.unbounded names) (← under names body)
  | .rigidQuant quantifier (.bounded groups) body =>
    return .rigidQuant quantifier (.bounded (← bounds groups))
      (← under (groups.flatMap (boundNames ·.names)) body)
  | .temporalQuant quantifier names body => return .temporalQuant quantifier names (← closed body)
  | .choose pattern domain predicate =>
    return .choose pattern (← domain.mapM go) (← under (patternNames pattern) predicate)
  | .setFilter pattern domain predicate =>
    return .setFilter pattern (← go domain) (← under (patternNames pattern) predicate)
  | .setMap body groups =>
    return .setMap (← under (groups.flatMap (boundNames ·.names)) body) (← bounds groups)
  | .function groups body =>
    return .function (← bounds groups) (← under (groups.flatMap (boundNames ·.names)) body)
  | .setEnum items => return .setEnum (← items.mapM go)
  | .tuple items => return .tuple (← items.mapM go)
  | .functionSet domain range => return .functionSet (← go domain) (← go range)
  | .index fn args => return .index (← go fn) (← args.mapM go)
  | .record fields => return .record (← fields.mapM fun field => return { field with value := ← go field.value })
  | .recordSet fields =>
    return .recordSet (← fields.mapM fun field => return { field with value := ← go field.value })
  | .field record name => return .field (← go record) name
  | .except base updates =>
    let updates ← updates.mapM fun update => do
      let path ← update.path.mapM fun
        | .index args => return .index (← args.mapM closed)
        | component => return component
      return ⟨path, ← closed update.value⟩
    return .except (← go base) updates
  | .action kind body subscript => return .action kind (← closed body) (← closed subscript)
  | .fairness kind subscript action => return .fairness kind (← closed subscript) (← closed action)
  | .labeled ⟨label, parameters⟩ body => do
    unless position.admitted do throw (.unsupportedLabel unit label)
    -- TLA+2 §6.1 fine print: distinct parameters, exactly the bound identifiers
    -- introduced since the containing label.
    unless parameters.Nodup && parameters.all position.bound.contains &&
        position.bound.all parameters.contains do
      throw (.labelParameters unit label)
    let (siblings, found) ← get
    if siblings.contains label then throw (.duplicateLabel unit label)
    set (([] : List Ident), found)
    let body ← rewriteLabels unit labels { admitted := true, outermost := false } body
    let (_, found) ← get
    set (label :: siblings, if position.outermost then (label, parameters, body) :: found else found)
    return body

/-- Rewrite the selections in a statement or step expression. Labels in
statements are outside the profile. -/
private def rewriteStatement (unit : Nat) (labels : List LabelDef) (expr : Expr) :
    Except Diagnostic Expr :=
  (rewriteLabels unit labels { admitted := false } expr).run' ([], [])

/-- The goal after `WITNESS e \in S` on the goal `\E x \in S : P`, as
`LET x == e IN P`. The resolver resolves `e` in the scope of the goal, outside
the binder, and the lowerer substitutes it by binding identity, so a binder in
`P` cannot capture a name in `e`. Returns `e \in S` and the instance. Only a
goal written as one bounded `\E` with one identifier is admitted. -/
private def witnessGoal (unit : Nat) (goal : Expr) : List Expr →
    Except Diagnostic (Expr × Expr)
  | [membership@(.infix (.symbol "\\in") element _)] =>
    match goal with
    | .rigidQuant .exists (.bounded [⟨.names [name], _⟩]) body =>
      return (membership,
        .letIn [.definition (.operator .ordinary (.ident name []) element)] body)
    | _ => throw (.unsupportedWitness unit)
  | _ => throw (.unsupportedWitness unit)

/-- The units of `SUFFICES ASSUME NEW x \in S PROVE P` projected at `index`:
a generated constant `new:index` for `x`, the assertion `\A x \in S : P`, the
domain formula `new:index \in S` and the reduced goal `LET x == new:index IN P`.
Source cannot name the constant, so it is visible only where the projection
adds `LET x == new:index`, which is the rest of the block. Returns the units,
the reduced goal before wrapping, and the wrapper for the rest of the block. -/
private def sufficesUnits (unit index : Nat) (rewrite : Expr → Except Diagnostic Expr)
    (wrap : Expr → Expr) : Statement → Except Diagnostic (List ModuleUnit × Expr × (Expr → Expr))
  | .assumeProve .plain [.newBoundConstant name domain] .plain body => do
    let domain ← rewrite domain
    let body ← rewrite body
    let constant : Ident := s!"new:{index}"
    let eigen : Expr := .ref (.operator (.ident constant)) [] []
    let inner := fun (expr : Expr) =>
      Expr.letIn [.definition (.operator .ordinary (.ident name []) eigen)] expr
    return ([.constants [.ident constant 0],
      expressionUnit (index + 1) none
        (wrap (.rigidQuant .forall (.bounded [⟨.names [name], domain⟩]) body)),
      expressionUnit (index + 2) none (wrap (.infix (.symbol "\\in") eigen domain)),
      expressionUnit (index + 3) none (wrap (inner body))], body, wrap ∘ inner)
  | _ => throw (.unsupportedSuffices unit)

/-- The bounded constants `NEW x₁ \in S₁, …, NEW xₖ \in Sₖ` of an `ASSUME` list when every
assumption is one, in source order. -/
private def boundConstants : List Hypothesis → Option (List (Ident × Expr))
  | [] => some []
  | .newBoundConstant name domain :: rest => ((name, domain) :: ·) <$> boundConstants rest
  | _ => none

/-- The units of `SUFFICES ASSUME NEW x₁ \in S₁, …, NEW xₖ \in Sₖ PROVE P`, `k ≥ 2`, projected
at `index`, read as `SUFFICES ASSUME NEW x₁ \in S₁ PROVE \A x₂ \in S₂ : … \A xₖ \in Sₖ : P`
followed, for each later `xᵢ`, by the declaration of `xᵢ` on the goal `\A xᵢ \in Sᵢ : …`:

* `index + i - 1` declares a generated constant `cᵢ`, named `new:(index + i - 1)`;
* `index + k` is the assertion `\A x₁ \in S₁ : … \A xₖ \in Sₖ : P`, nested in source order, so
  `Sᵢ` is resolved where `x₁, …, xᵢ₋₁` are bound and may mention them;
* `index + k + 2i - 1` is the domain formula `cᵢ \in Sᵢ` and `index + k + 2i` the reduced goal
  `\A xᵢ₊₁ \in Sᵢ₊₁ : … P`, each inside `LET x₁ == c₁, …, xᵢ₋₁ == cᵢ₋₁` (the domain formula)
  or `LET x₁ == c₁, …, xᵢ == cᵢ` (the reduced goal). The last reduced goal is `P`.

Source cannot name the constants, so `xᵢ` names `cᵢ` only where the projection adds its `LET`:
in the later domain formulas, the later reduced goals and the rest of the block. The step's own
proof sees none of them. Declarations are kept in source order and never merged or reordered,
and two `NEW`s of the same name, or one already in scope, fail as binders of the assertion
(`conflictingName`). Returns the units, the pairs of domain-formula and reduced-goal units in
order, `P` before wrapping, and the wrapper for the rest of the block. -/
private def telescopeUnits (index : Nat) (rewrite : Expr → Except Diagnostic Expr)
    (wrap : Expr → Expr) (declarations : List (Ident × Expr)) (body : Expr) :
    Except Diagnostic (List ModuleUnit × List (Nat × Nat) × Expr × (Expr → Expr)) := do
  let declarations ← declarations.mapM fun (name, domain) => return (name, ← rewrite domain)
  let body ← rewrite body
  let count := declarations.length
  let constant := fun (offset : Nat) => s!"new:{index + offset}"
  let quantified := fun (bound : List (Ident × Expr)) => bound.foldr (fun (name, domain) inner =>
    Expr.rigidQuant .forall (.bounded [⟨.names [name], domain⟩]) inner) body
  let mut units : Array ModuleUnit :=
    ((List.range count).map fun offset => ModuleUnit.constants [.ident (constant offset) 0]).toArray
  units := units.push (expressionUnit (index + count) none (wrap (quantified declarations)))
  let mut pairs : Array (Nat × Nat) := #[]
  let mut enclosing := wrap
  for ((name, domain), offset) in declarations.zipIdx do
    let eigen : Expr := .ref (.operator (.ident (constant offset))) [] []
    let membership := index + count + 2 * offset + 1
    units := units.push
      (expressionUnit membership none (enclosing (.infix (.symbol "\\in") eigen domain)))
    let outer := enclosing
    enclosing := fun expr =>
      outer (.letIn [.definition (.operator .ordinary (.ident name []) eigen)] expr)
    units := units.push (expressionUnit (membership + 1) none
      (enclosing (quantified (declarations.drop (offset + 1)))))
    pairs := pairs.push (membership, membership + 1)
  return (units.toList, pairs.toList, body, enclosing)

/-- The units of `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`, `k ≥ 1`, projected at `index`,
read as `SUFFICES ASSUME NEW x \in S PROVE H₁ => (… => (Hₖ => F))` followed, for each `Hᵢ` in
order, by its introduction on the goal `Hᵢ => (… => F)`:

* `index` declares a generated constant `c`, named `new:index`;
* `index + 1` is the assertion `\A x \in S : H₁ => (H₂ => … (Hₖ => F))`;
* `index + 2` is the domain formula `c \in S` and `index + 3` the reduced goal
  `H₁ => (… => F)` inside `LET x == c`;
* `index + 2i + 2` is `Hᵢ` and `index + 2i + 3` the reduced goal `Hᵢ₊₁ => (… => F)`, both
  inside `LET x == c`. The last reduced goal is `F`.

As for one `NEW`, source cannot name `c`, so `x` names it only in the rest of the block; the
step's proof sees neither `x` nor any `Hᵢ`. Each `Hᵢ` and `F` are resolved where `x` is bound,
so a `NEW` name already in scope, or an `Hᵢ` or `F` that rebinds `x`, fails as a binder of the
assertion (`conflictingName`). Returns the units, the pairs of assumption and reduced-goal units
in order, `F` before wrapping, and the wrapper for the rest of the block. -/
private def assumingUnits (index : Nat) (rewrite : Expr → Except Diagnostic Expr)
    (wrap : Expr → Expr) (name : Ident) (domain : Expr) (premises : List Expr) (body : Expr) :
    Except Diagnostic (List ModuleUnit × List (Nat × Nat) × Expr × (Expr → Expr)) := do
  let domain ← rewrite domain
  let premises ← premises.mapM rewrite
  let body ← rewrite body
  let constant : Ident := s!"new:{index}"
  let eigen : Expr := .ref (.operator (.ident constant)) [] []
  let inner := fun (expr : Expr) =>
    wrap (Expr.letIn [.definition (.operator .ordinary (.ident name []) eigen)] expr)
  let implications := fun (assumed : List Expr) =>
    assumed.foldr (fun premise goal => Expr.infix (.symbol "=>") premise goal) body
  let mut units : Array ModuleUnit := #[.constants [.ident constant 0],
    expressionUnit (index + 1) none
      (wrap (.rigidQuant .forall (.bounded [⟨.names [name], domain⟩]) (implications premises))),
    expressionUnit (index + 2) none (wrap (.infix (.symbol "\\in") eigen domain)),
    expressionUnit (index + 3) none (inner (implications premises))]
  let mut pairs : Array (Nat × Nat) := #[]
  for (premise, offset) in premises.zipIdx do
    let assumed := index + 2 * offset + 4
    units := (units.push (expressionUnit assumed none (inner premise))).push
      (expressionUnit (assumed + 1) none (inner (implications (premises.drop (offset + 1)))))
    pairs := pairs.push (assumed, assumed + 1)
  return (units.toList, pairs.toList, body, inner)

/-- The units of `TAKE x \in S` on the current goal `\A y \in T : P`, projected
at `index`: a generated constant `new:index` for `x`, the domain formula
`new:index \in S` and the reduced goal `LET y == new:index IN P`. The reduced
goal keeps the goal's own bound name, so `x` and `y` may differ and a binder
`x` in `P` is not captured. The rest of the block is projected inside
`LET x == new:index`. A fourth unit, `LET x == new:index IN x`, resolves `x`
there even when the rest of the block is empty, so a name already in scope
fails with `conflictingName`. Returns the units, the current goal of the rest
of the block, which is `P` when `x` is `y` and otherwise `LET y == x IN P`, and
the wrapper for the rest of the block. -/
private def takeUnits (unit index : Nat) (rewrite : Expr → Except Diagnostic Expr)
    (wrap : Expr → Expr) (goal : Expr) :
    RigidBinders → Except Diagnostic (List ModuleUnit × Expr × (Expr → Expr))
  | .bounded [⟨.names [name], domain⟩] =>
    match goal with
    | .rigidQuant .forall (.bounded [⟨.names [bound], _⟩]) body => do
      let domain ← rewrite domain
      let constant : Ident := s!"new:{index}"
      let named := fun (x : Ident) => Expr.ref (.operator (.ident x)) [] []
      let define := fun (x : Ident) (value expr : Expr) =>
        Expr.letIn [.definition (.operator .ordinary (.ident x []) value)] expr
      let eigen := named constant
      let current := if name == bound then body else define bound (named name) body
      return ([.constants [.ident constant 0],
        expressionUnit (index + 1) none (wrap (.infix (.symbol "\\in") eigen domain)),
        expressionUnit (index + 2) none (wrap (define bound eigen body)),
        expressionUnit (index + 3) none (wrap (define name eigen (named name)))],
        current, wrap ∘ define name eigen)
    | _ => throw (.unsupportedTake unit)
  | _ => throw (.unsupportedTake unit)

/-- The assumptions of `ASSUME H₁, …, Hₖ PROVE F` when every one is an ordinary formula: no
`NEW`, no label. -/
private def ordinaryPremises : List Hypothesis → Option (List Expr)
  | [] => some []
  | .statement (.expr premise) :: rest => (premise :: ·) <$> ordinaryPremises rest
  | _ => none

/-- The units of `PICK x \in S : P` projected at `index`: a generated constant
`new:index` for `x`, the existential `\E x \in S : P`, the domain formula
`new:index \in S` and the instance `LET x == new:index IN P`. The step's proof
proves the existential outside the scope of `x`, so `x` is bound only by the
existential there. The rest of the block is projected inside
`LET x == new:index`, so `x` names the constant there and nowhere else. As in
SANY, the existential's binder fails with `conflictingName` when `x` is
already declared, and so does a later binder of `x` in the rest of the block.
Returns the units, the existential before wrapping, and the wrapper for the
rest of the block. -/
private def pickUnits (unit index : Nat) (rewrite : Expr → Except Diagnostic Expr)
    (wrap : Expr → Expr) :
    RigidBinders → Expr → Except Diagnostic (List ModuleUnit × Expr × (Expr → Expr))
  | .bounded [⟨.names [name], domain⟩], predicate => do
    let domain ← rewrite domain
    let body ← rewrite predicate
    let constant : Ident := s!"new:{index}"
    let eigen : Expr := .ref (.operator (.ident constant)) [] []
    let inner := fun (expr : Expr) =>
      Expr.letIn [.definition (.operator .ordinary (.ident name []) eigen)] expr
    let existential : Expr := .rigidQuant .exists (.bounded [⟨.names [name], domain⟩]) body
    return ([.constants [.ident constant 0],
      expressionUnit (index + 1) none (wrap existential),
      expressionUnit (index + 2) none (wrap (.infix (.symbol "\\in") eigen domain)),
      expressionUnit (index + 3) none (wrap (inner body))], existential, wrap ∘ inner)
  | _, _ => throw (.unsupportedPick unit)

mutual
/-- `wrap` adds the `LET` definitions of the `NEW` and `TAKE` constants in
scope to each projected expression. -/
private def projectProof (rewrite : Expr → Except Diagnostic Expr) (wrap : Expr → Expr)
    (unit : Nat) (profiled : Bool) (goal : Expr) (prefixUnits : Array ModuleUnit)
    (proof : Option Proof) :
    Except Diagnostic (Array ModuleUnit × ProofPlan) := do
  let some (.steps steps qedLabel qed) := proof | return (prefixUnits, .leaf proof)
  let some { label := ⟨.explicit level, _⟩, .. } := steps.head?
    | throw (.unsupportedProof unit)
  -- SANY reads proof levels as signed Java integers.
  unless level < 2 ^ 31 do throw (.unsupportedProof unit)
  projectSteps rewrite wrap unit profiled level qedLabel qed goal [] prefixUnits steps
termination_by sizeOf proof

/-- `goal` is the current goal of the block, after label rewriting and before
wrapping. -/
private def projectSteps (rewrite : Expr → Except Diagnostic Expr) (wrap : Expr → Expr)
    (unit : Nat) (profiled : Bool) (level : Nat) (qedLabel : StepLabel) (qed : Option Proof)
    (goal : Expr)
    (labels : List Ident) (projected : Array ModuleUnit) (steps : List ProofStep) :
    Except Diagnostic (Array ModuleUnit × ProofPlan) := do
  match steps with
  | ⟨⟨.explicit stepLevel, some label⟩, .assert (.expr asserted) proof⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    let index := projected.size
    let asserted ← rewrite asserted
    let (withProof, plan) ← projectProof rewrite wrap unit profiled asserted
      (projected.push (expressionUnit index none (wrap asserted))) proof
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed goal (label :: labels)
        withProof rest
    return (withRest, .step ⟨level, label⟩ index plan tail)
  | ⟨⟨.explicit stepLevel, none⟩, .directive directive⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed goal labels projected rest
    return (withRest, .directive directive tail)
  | ⟨⟨.explicit stepLevel, none⟩, .witness values⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    let (membership, instantiated) ← witnessGoal unit goal (← values.mapM rewrite)
    let index := projected.size
    let withUnits := (projected.push (expressionUnit index none (wrap membership))).push
      (expressionUnit (index + 1) none (wrap instantiated))
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed instantiated labels withUnits rest
    return (withRest, .witness index (index + 1) tail)
  | ⟨⟨.explicit stepLevel, none⟩, .suffices (.expr asserted) proof⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    -- TLA+2 §7.4.4: the step's proof proves the current goal, and `F` becomes
    -- the current goal of the rest of the block. `F` is resolved where the step
    -- is written.
    let asserted ← rewrite asserted
    let index := projected.size
    let (withProof, plan) ← projectProof rewrite wrap unit profiled goal
      (projected.push (expressionUnit index none (wrap asserted))) proof
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed asserted labels withProof rest
    return (withRest, .sufficesFormula index plan tail)
  | ⟨⟨.explicit stepLevel, none⟩,
      .suffices (.assumeProve .plain [.statement (.expr premise)] .plain conclusion) proof⟩ ::
      rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    -- TLA+2 §7.4.4: the step's proof proves the current goal. After it, `F`
    -- becomes the current goal and `H` is a fact. Both are resolved where the
    -- step is written.
    let premise ← rewrite premise
    let conclusion ← rewrite conclusion
    let index := projected.size
    let withUnits := (projected.push (expressionUnit index none (wrap premise))).push
      (expressionUnit (index + 1) none (wrap conclusion))
    let (withProof, plan) ← projectProof rewrite wrap unit profiled goal withUnits proof
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed conclusion labels withProof rest
    return (withRest, .sufficesSequent index (index + 1) plan tail)
  | ⟨⟨.explicit stepLevel, none⟩, .suffices statement proof⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    let index := projected.size
    if let .assumeProve .plain hypotheses .plain conclusion := statement then
      if let some premises@(_ :: _ :: _) := ordinaryPremises hypotheses then
        -- Only `prepareProofWith` projects an unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` with
        -- several ordinary assumptions (`profiled`); `prepare` refuses it, as before.
        unless profiled do throw (.unsupportedSuffices unit)
        -- TLA+2 §7.4.4 and tlapm (`Proof.Gen.prove_assertion`): the step's proof proves the
        -- current goal; after it `F` is the current goal, and each `Hᵢ` is its own fact. All are
        -- resolved where the step is written. Each `Hᵢ` gets its own unit, which keys its fact.
        let premises ← premises.mapM rewrite
        let conclusion ← rewrite conclusion
        let count := premises.length
        let withPremises := premises.zipIdx.foldl (fun units (premise, offset) =>
          units.push (expressionUnit (index + offset) none (wrap premise))) projected
        let withUnits :=
          withPremises.push (expressionUnit (index + count) none (wrap conclusion))
        let (withProof, plan) ← projectProof rewrite wrap unit profiled goal withUnits proof
        let (withRest, tail) ← projectSteps rewrite wrap unit profiled level qedLabel qed
          conclusion labels withProof rest
        return (withRest, .sufficesComponents ((List.range count).map (index + ·))
          (index + count) plan tail)
      if let .newBoundConstant name domain :: formulas := hypotheses then
        if let some premises@(_ :: _) := ordinaryPremises formulas then
          -- Only `prepare` projects an unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`;
          -- `prepareProofWith` refuses it, as before: a profile's steps declare no constants.
          if profiled then throw (.unsupportedSuffices unit)
          -- TLA+2 §7.4.4 and pinned tlapm (`tests/semantics/tla-suffices-new-assumptions`): the
          -- step's proof proves the current goal, outside the scope of `x`, with the assertion
          -- usable. The rest of the block proves `F` with `x` declared, its domain formula usable
          -- under `ONLY` as well, and each `Hᵢ` its own fact, in order, dropped by `ONLY`. The
          -- step is read as `suffices` for `x` followed by one `assume` per `Hᵢ`.
          let (units, pairs, reduced, inner) ←
            assumingUnits index rewrite wrap name domain premises conclusion
          let (withProof, plan) ←
            projectProof rewrite wrap unit profiled goal (projected ++ units.toArray) proof
          let (withRest, tail) ← projectSteps rewrite inner unit profiled level qedLabel qed
            reduced labels withProof rest
          let assumed := pairs.foldr (fun (premise, reduced) rest =>
            ProofPlan.assume premise reduced rest) tail
          return (withRest, .suffices (index + 1) (index + 2) (index + 3) plan assumed)
      if let some declarations@(_ :: _ :: _) := boundConstants hypotheses then
        -- TLA+2 §7.4.4 and pinned tlapm (`tests/semantics/tla-suffices-new-telescope`): the
        -- step's proof proves the current goal, outside the scope of every `xᵢ`, with the
        -- assertion `\A x₁ \in S₁ : … \A xₖ \in Sₖ : P` usable. The rest of the block proves `P`
        -- with `x₁, …, xₖ` declared, in order, and their domain formulas usable. The step is read
        -- as its first `NEW` (`suffices`) followed by one `declare` for each later one.
        let (units, pairs, reduced, inner) ←
          telescopeUnits index rewrite wrap declarations conclusion
        let sufficient := index + declarations.length
        let some (membership, firstReduced) := pairs.head? | throw (.unsupportedSuffices unit)
        let (withProof, plan) ←
          projectProof rewrite wrap unit profiled goal (projected ++ units.toArray) proof
        let (withRest, tail) ←
          projectSteps rewrite inner unit profiled level qedLabel qed reduced labels withProof rest
        let declared := pairs.tail.foldr (fun (membership, reduced) rest =>
          ProofPlan.declare membership reduced rest) tail
        return (withRest, .suffices sufficient membership firstReduced plan declared)
    let (units, reduced, inner) ← sufficesUnits unit index rewrite wrap statement
    -- TLA+2 §7.4.4: the step's proof proves the current goal, outside the
    -- scope of `x`. The rest of the block proves the reduced goal.
    let (withProof, plan) ←
      projectProof rewrite wrap unit profiled goal (projected ++ units.toArray) proof
    let (withRest, tail) ←
      projectSteps rewrite inner unit profiled level qedLabel qed reduced labels withProof rest
    return (withRest, .suffices (index + 1) (index + 2) (index + 3) plan tail)
  | ⟨⟨.explicit stepLevel, some label⟩, .suffices (.expr asserted) proof⟩ :: rest =>
    -- Only `prepareProofWith` projects a named `SUFFICES F` (`profiled`); `prepare` and
    -- `prepareLeafWith` refuse it, as every other named `SUFFICES`.
    unless profiled do throw (.unsupportedSuffices unit)
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    -- TLA+2 §§7.4.4 and 7.6.2: as for the unnamed step, the step's proof proves the current
    -- goal and `F` becomes the current goal of the rest of the block. Inside the step's proof
    -- its name denotes `F`; after the step it denotes the assumptions of `F`, of which there
    -- are none, so the rest of the block is not given the name.
    let asserted ← rewrite asserted
    let index := projected.size
    let (withProof, plan) ← projectProof rewrite wrap unit profiled goal
      (projected.push (expressionUnit index none (wrap asserted))) proof
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed asserted (label :: labels)
        withProof rest
    return (withRest, .namedSufficesFormula ⟨level, label⟩ index plan tail)
  | ⟨⟨.explicit stepLevel, some label⟩,
      .suffices statement@(.assumeProve .plain [.newBoundConstant _ _] .plain _) proof⟩ :: rest =>
    -- Only `prepare` projects a named `SUFFICES ASSUME NEW x \in S PROVE P` with one bounded
    -- `NEW` and no other assumption. A profile's steps declare no constants, so
    -- `prepareProofWith` refuses it, as before.
    if profiled then throw (.unsupportedSuffices unit)
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    -- TLA+2 §§7.4.4, 7.6.2: the units, the step's proof and the rest of the block are those of
    -- the unnamed step, with `x` declared only in the rest of the block. The name is in scope
    -- in both parts; `resolveProof` gives it its meaning on each side.
    let index := projected.size
    let (units, reduced, inner) ← sufficesUnits unit index rewrite wrap statement
    let (withProof, plan) ←
      projectProof rewrite wrap unit profiled goal (projected ++ units.toArray) proof
    let (withRest, tail) ← projectSteps rewrite inner unit profiled level qedLabel qed reduced
      (label :: labels) withProof rest
    return (withRest,
      .namedSuffices ⟨level, label⟩ (index + 1) (index + 2) (index + 3) plan tail)
  | ⟨⟨.explicit stepLevel, some label⟩,
      .suffices (.assumeProve .plain hypotheses .plain conclusion) proof⟩ :: rest => do
    -- Only `prepareProofWith` projects a named `SUFFICES ASSUME H₁, …, Hₖ PROVE F` whose
    -- assumptions are ordinary formulas (`profiled`); `prepare` and `prepareLeafWith` refuse it,
    -- and a `NEW` or labelled assumption is refused as before.
    let some premises := ordinaryPremises hypotheses | throw (.unsupportedSuffices unit)
    if premises.isEmpty then throw (.unsupportedSuffices unit)
    unless profiled do throw (.unsupportedSuffices unit)
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    -- TLA+2 §§7.4.4 and 7.6.2: as for the unnamed step, the step's proof proves the current
    -- goal, and after it `F` is the current goal. Inside the step's proof its name denotes the
    -- sequent `ASSUME H₁, …, Hₖ PROVE F`; after the step it denotes the conjunction of the
    -- assumptions (tlapm `Proof.Gen.prove_assertion`, `assumed_facts`), and no `Hᵢ` is a fact
    -- on its own, so the rest of the block, and the blocks nested in it, are given the name.
    let premises ← premises.mapM rewrite
    let conclusion ← rewrite conclusion
    let index := projected.size
    let count := premises.length
    let withPremises := premises.zipIdx.foldl (fun units (premise, offset) =>
      units.push (expressionUnit (index + offset) none (wrap premise))) projected
    let withUnits := withPremises.push (expressionUnit (index + count) none (wrap conclusion))
    -- The formula the name denotes after the step: `H` itself for one assumption, so that the
    -- one-assumption projection is unchanged; otherwise the bulleted conjunction, projected only
    -- to give the name a unit. The client builds its own conjunction from the lowered `Hᵢ`.
    let (withUnits, denoted) := match premises with
      | [_] => (withUnits, index)
      | _ => (withUnits.push (expressionUnit (index + count + 1) none
          (wrap (.junction .conjunction premises))), index + count + 1)
    let (withProof, plan) ← projectProof rewrite wrap unit profiled goal withUnits proof
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed conclusion (label :: labels)
        withProof rest
    return (withRest, .namedSufficesSequent ⟨level, label⟩
      ((List.range count).map (index + ·)) (index + count) denoted plan tail)
  | ⟨⟨.explicit _, some _⟩, .suffices .. ⟩ :: _ => throw (.unsupportedSuffices unit)
  | ⟨⟨.explicit stepLevel, none⟩, .take binders⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    let index := projected.size
    -- TLA+2 §7.5.5: `TAKE x \in S` is `SUFFICES ASSUME NEW CONSTANT x \in S
    -- PROVE P` whose proof may use only the domain formula. The rest of the
    -- block proves `P` with `x` declared.
    let (units, current, inner) ← takeUnits unit index rewrite wrap goal binders
    let (withRest, tail) ←
      projectSteps rewrite inner unit profiled level qedLabel qed current labels
        (projected ++ units.toArray) rest
    return (withRest, .take (index + 1) (index + 2) tail)
  | ⟨⟨.explicit _, some _⟩, .take ..⟩ :: _ => throw (.unsupportedTake unit)
  | ⟨⟨.explicit stepLevel, none⟩, .pick binders predicate proof⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    let index := projected.size
    let (units, existential, inner) ← pickUnits unit index rewrite wrap binders predicate
    -- TLA+2 §7.4.5: the step's proof proves `\E x \in S : P` in the state
    -- before the step, so `x` is not declared there. The rest of the block
    -- keeps the current goal, with `x` declared.
    let (withProof, plan) ←
      projectProof rewrite wrap unit profiled existential (projected ++ units.toArray) proof
    let (withRest, tail) ←
      projectSteps rewrite inner unit profiled level qedLabel qed goal labels withProof rest
    return (withRest, .pick (index + 1) (index + 2) (index + 3) plan tail)
  | ⟨⟨.explicit _, some _⟩, .pick ..⟩ :: _ => throw (.unsupportedPick unit)
  | ⟨⟨.explicit stepLevel, none⟩, .have fact⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    -- TLA+2 §7.5.4: the current goal must be written `H => G`. The step is
    -- `SUFFICES ASSUME F PROVE G` with a `BY ONLY` proof, so `F` must follow
    -- from `H`, and the rest of the block proves `G`. `F` is resolved where the
    -- step is written.
    let .infix (.symbol "=>") antecedent reduced := goal | throw (.unsupportedHave unit)
    let fact ← rewrite fact
    let index := projected.size
    let withUnits := ((projected.push (expressionUnit index none (wrap antecedent))).push
      (expressionUnit (index + 1) none (wrap fact))).push
      (expressionUnit (index + 2) none (wrap reduced))
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed reduced labels withUnits rest
    return (withRest, .have index (index + 1) (index + 2) tail)
  | ⟨⟨.explicit stepLevel, some label⟩, .have fact⟩ :: rest =>
    -- Only `prepareProofWith` projects a named `HAVE` (`profiled`); `prepare` and
    -- `prepareLeafWith` refuse it here, as before.
    unless profiled do throw (.unsupportedHave unit)
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    -- TLA+2 §7.5.4 and §7.6.2: as for the unnamed step, the current goal must be
    -- written `H => G`, and the rest of the block proves `G`. The step is the
    -- named `SUFFICES ASSUME F PROVE G`, so after it its name denotes `F`.
    let .infix (.symbol "=>") antecedent reduced := goal | throw (.unsupportedHave unit)
    let fact ← rewrite fact
    let index := projected.size
    let withUnits := ((projected.push (expressionUnit index none (wrap antecedent))).push
      (expressionUnit (index + 1) none (wrap fact))).push
      (expressionUnit (index + 2) none (wrap reduced))
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed reduced (label :: labels)
        withUnits rest
    return (withRest, .namedHave ⟨level, label⟩ index (index + 1) (index + 2) tail)
  | ⟨⟨.explicit stepLevel, some label⟩, .caseOf condition proof⟩ :: rest =>
    unless stepLevel == level do throw (.unsupportedProof unit)
    if labels.contains label then
      throw (.duplicateStepLabel unit level label)
    -- TLA+2 §7.4.2: `CASE P` is `ASSUME P PROVE G` for the current goal `G`. Its
    -- proof proves `G`, and the rest of the block keeps the goal `G`. `P` is
    -- resolved where the step is written.
    let condition ← rewrite condition
    let index := projected.size
    let (withProof, plan) ← projectProof rewrite wrap unit profiled goal
      (projected.push (expressionUnit index none (wrap condition))) proof
    let (withRest, tail) ←
      projectSteps rewrite wrap unit profiled level qedLabel qed goal (label :: labels)
        withProof rest
    return (withRest, .caseOf ⟨level, label⟩ index plan tail)
  | ⟨⟨.explicit _, none⟩, .caseOf ..⟩ :: _ => throw (.unsupportedCase unit)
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

/-- A named nullary `INSTANCE` definition that `prepareWithInstances` keeps out
of the projection. `unit` is its source unit, and `before` is the number of
projected units that precede it, so projected units below `before` are
declared before it in source. -/
public structure InstanceDeclaration where
  unit : Nat
  name : Ident
  before : Nat
  definition : ModuleUnit

/-- A source operator definition: its name, source unit and projected unit. -/
private structure SourceDefinition where
  name : Option Ident
  unit : Nat
  projected : Nat

/-- Project expressions to nullary definitions for the existing resolver and lowerer.
Local hypotheses and step goals get fresh private-to-the-projection names.
Each outermost label of an operator definition adds a generated definition
right after it, and selections of earlier labels become calls of those
definitions. Module-level `USE` and `HIDE` are returned with their source units.
With `instances`, named nullary `INSTANCE` definitions are returned instead of
rejected, and are not projected. `EXTENDS` may name only modules in `extensible`, and
only the theorem named `declaring` may have `NEW c \in S` hypotheses: each becomes
`CONSTANT c` and the domain formula `c \in S`, at the hypothesis's position. Both are
empty by default, so the default profile refuses every `EXTENDS` and every theorem-level
`NEW`. A named `HAVE` step, a named `SUFFICES F` step and a named
`SUFFICES ASSUME H₁, …, Hₖ PROVE F` step with ordinary formula assumptions are projected only
with `profiled` (`ProofPlan.namedHave`,
`ProofPlan.namedSufficesFormula`, `ProofPlan.namedSufficesSequent`), which only
`prepareProofWith` sets; otherwise they are refused (`unsupportedHave`,
`unsupportedSuffices`). -/
private def project (source : Surface.Module) (instances : Bool := false)
    (extensible : List Ident := []) (declaring : Option Ident := none)
    (profiled : Bool := false) :
    Except Diagnostic (Surface.Module × List StatementPlan × List SourceDefinition ×
      List (Nat × Directive) × List InstanceDeclaration) := do
  unless source.extendsModules.all extensible.contains do throw .imports
  let mut declarations := []
  let mut projected := #[]
  let mut plans := []
  let mut definitions := []
  let mut directives := []
  let mut names : List Ident := []
  let mut labels : List LabelDef := []
  for (unit, index) in source.units.zipIdx do
    let (kind, name, hypotheses, goal) :
        StatementKind (Option Proof) × Option Ident × List ProjectedHypothesis × Expr ← match unit with
      | .assumption name body => pure (.assumption, name, [], body)
      | .theoremDecl ⟨name, statement, proof⟩ =>
        match statement with
        | .expr goal => pure (.theoremDecl proof, name, [], goal)
        | .assumeProve .plain hypotheses .plain goal =>
          let hypotheses ← hypotheses.mapM fun
            | .statement (.expr (.labeled ⟨label, []⟩ expression)) =>
              if name.isSome then pure (.fact (some label) expression)
              else throw (.unsupportedStatement index)
            | .statement (.expr (.labeled ..)) => throw (.unsupportedStatement index)
            | .statement (.expr expression) => pure (.fact none expression)
            | .newBoundConstant constant domain =>
              if declaring.isSome && name == declaring then pure (.domain constant domain)
              else throw (.unsupportedStatement index)
            | _ => throw (.unsupportedStatement index)
          pure (.theoremDecl proof, name, hypotheses, goal)
        | _ => throw (.unsupportedStatement index)
      | .definition (.operator visibility head body) =>
        let name := match head with
          | .ident name _ => some name
          | _ => none
        -- Only identifier definitions have selectable labels.
        let (body, _, found) ← (rewriteLabels index labels { admitted := name.isSome } body).run ([], [])
        definitions := ⟨name, index, projected.size⟩ :: definitions
        projected := projected.push (.definition (.operator visibility head body))
        if let .ident owner parameters := head then
          for (label, labelParameters, selected) in found.reverse do
            let entry : LabelDef := ⟨owner, label, parameters.length, labelParameters⟩
            projected := projected.push (.definition (.operator .ordinary
              (.ident entry.generated (parameters ++ labelParameters.map (.ident · 0))) selected))
            labels := entry :: labels
        continue
      | .constants _ | .variables _ =>
        projected := projected.push unit
        continue
      | .definition (.namedInstance _ name [] _) =>
        unless instances do throw (.unsupportedUnit index)
        if names.contains name then throw (.nameConflict index name)
        names := name :: names
        declarations := ⟨index, name, projected.size, unit⟩ :: declarations
        continue
      | .directive directive =>
        directives := (index, directive) :: directives
        continue
      | _ => throw (.unsupportedUnit index)
    if let some name := name then
      if names.contains name then throw (.nameConflict index name)
      names := name :: names
    let mut locals := []
    let mut domains := []
    let mut hypothesisLabels := []
    let rewrite := rewriteStatement index labels
    for hypothesis in hypotheses do
      match hypothesis with
      | .fact label hypothesis =>
        if let some label := label then
          if hypothesisLabels.contains label then throw (.duplicateHypothesisLabel index label)
          hypothesisLabels := label :: hypothesisLabels
        locals := (projected.size, label) :: locals
        projected := projected.push (expressionUnit projected.size none (← rewrite hypothesis))
      | .domain constant domain =>
        -- TLA+2 §7.3: `NEW c \in S` declares `c` for the rest of the statement and
        -- makes `c \in S` a declaration domain.
        projected := projected.push (.constants [.ident constant 0])
        let membership : Expr :=
          .infix (.symbol "\\in") (.ref (.operator (.ident constant)) [] []) domain
        domains := projected.size :: domains
        projected := projected.push (expressionUnit projected.size none (← rewrite membership))
    let goal ← rewrite goal
    let (kind, withSteps) : StatementKind ProofPlan × Array ModuleUnit ← match kind with
      | .assumption => pure (.assumption, projected)
      | .theoremDecl proof => do
        let (withSteps, plan) ← projectProof rewrite id index profiled goal projected proof
        pure (.theoremDecl plan, withSteps)
    projected := withSteps
    let goalIndex := projected.size
    -- Steps see the preceding module declarations. Only formula statements bind an expression name.
    projected := projected.push (expressionUnit goalIndex
      (if hypotheses.isEmpty then name else none) goal)
    plans := ⟨index, kind, name, goalIndex, locals.reverse, domains.reverse⟩ :: plans
  return ({ source with units := projected.toList }, plans.reverse, definitions.reverse,
    directives.reverse, declarations.reverse)

/-- A fact citation with the projected units of its formula and, for a theorem,
its hypotheses. -/
private abbrev CitedFact := FactRef × Nat × List Nat

/-- The names a proof can cite at one point: earlier module facts, the owning
theorem's labelled hypotheses, visible steps and earlier source definitions. -/
private structure Names where
  unit : Nat
  owner : Option Ident
  hypotheses : List (Nat × Option Ident)
  known : List (Ident × CitedFact)
  definitions : List (Ident × Nat × Nat)
  visible : List (StepName × Nat)
  /-- Named `CASE` steps, innermost first. Inside a step's proof its name cites
  its condition, and after the step it cites the branch. Under `prepareProofWith`
  it also holds named `SUFFICES F` and `SUFFICES ASSUME H₁, …, Hₖ PROVE F` steps, whose
  name cites `F`, or the sequent, inside the step's proof. -/
  cases : List (StepName × CitedFact) := []
  /-- Named nullary `INSTANCE` namespaces declared before the statement. Only
  `prepareWithInstances` fills it. -/
  instances : List Ident := []
  /-- The projected unit of the owning statement's goal, the citation view of
  an instance citation. -/
  goal : Nat := 0
  /-- Named `SUFFICES ASSUME NEW x \in S PROVE P` steps whose proof contains this point. Their
  name cites `\A x \in S : P` (through `cases`), which is also usable uncited, and `HIDE` cannot
  name it: pinned tlapm rejects hiding it unless a `USE` made it usable. -/
  sealed : List StepName := []
  /-- Named `SUFFICES ASSUME NEW x \in S PROVE P` steps after which this point comes, in their
  block or a block nested in it. There the name denotes `TRUE` (`vacuousStepCitation`). -/
  vacuous : List StepName := []

/-- Resolve a fact name used in `BY`, `USE` or `HIDE`. Formulas, selectors and
`MODULE` names are outside the profile. Names are read by `LeafScope.Name.ofCitation`,
and `T!lab` names a hypothesis only by `LeafScope.citesHypothesis`, the rules the
solver-backed leaf adapters share. -/
private def Names.fact (names : Names) (citation : Citation) : Except Diagnostic CitedFact :=
  match LeafScope.Name.ofCitation citation with
  | some (.ident cited) =>
    match names.known.lookup cited with
    | some fact => pure fact
    | none => throw (.factNotInScope names.unit cited)
  | some (.qualified owner label []) =>
    -- Labels of one theorem are distinct (`project`), so `ambiguous` does not arise.
    match LeafScope.lookupUnique (LeafScope.citesHypothesis names.owner owner label ·.2)
        names.hypotheses with
    | .found (index, _) => pure (.hypothesis label, index, [])
    | .missing => throw (.hypothesisNotInScope names.unit owner label)
    | .ambiguous => throw (.duplicateHypothesisLabel names.unit label)
  | some (.step citedLevel label) =>
    let cited : StepName := ⟨citedLevel, label⟩
    if names.vacuous.contains cited then throw (.vacuousStepCitation names.unit citedLevel label)
    else match names.cases.lookup cited, names.visible.lookup cited with
      | some fact, _ => pure fact
      | none, some index => pure (.step cited, index, [])
      | none, none => throw (.stepNotInScope names.unit citedLevel label)
  | some (.qualified ..) | none => throw (.unsupportedCitation names.unit)

/-- Resolve a fact name cited by a `BY` leaf. Besides the names of `Names.fact`,
`P!…!Q!T` whose head `P` is an `INSTANCE` namespace in `instances` cites the
imported theorem `T`. Its citation view is that of the owning statement's goal.
`checkFact` certifies nothing from the fact, whatever its view. A name that is not an instance namespace falls through
to `Names.fact`, so the default profile is unchanged. -/
private def Names.leafFact (names : Names) (citation : Citation) : Except Diagnostic CitedFact :=
  match citation with
  | .expr (.ref (.operator (.ident head)) [] segments@(_ :: _)) =>
    if names.instances.contains head && names.owner != some head then do
      let path ← segments.mapM fun
        | .named (.ident segment) [] => pure segment
        | _ => throw (.unsupportedCitation names.unit)
      let some name := path.getLast? | throw (.unsupportedCitation names.unit)
      pure (.instanceTheorem (head :: path.dropLast) name, names.goal, [])
    else names.fact citation
  | _ => names.fact citation

/-- Resolve a `DEF` name to its source and projected units. Only operator
definitions declared before the citing statement are in this list, so formals,
`LET` definitions, labels and statement names are rejected. -/
private def Names.definition (names : Names) : Citation → Except Diagnostic (Nat × Nat)
  | .expr (.ref (.operator (.ident cited)) [] []) =>
    match names.definitions.lookup cited with
    | some definition => pure definition
    | none => throw (.definitionNotInScope names.unit cited)
  | _ => throw (.unsupportedCitation names.unit)

/-- The facts and definitions made usable by `USE` and not hidden since. Facts
are known facts resolved at the directive. Definitions are pairs of source and
projected units. -/
private structure Scope where
  facts : List CitedFact := []
  defs : List (Nat × Nat) := []
  /-- Domain formulas of `NEW` declarations in scope. As in TLA+2 §§7.3, 7.5.3
  they stay usable under `ONLY` and cannot be hidden. -/
  domains : List CitedFact := []
  /-- Bodies of unnamed `PICK` steps in scope. As in TLA+2 §7.4.5 they are
  usable, and `ONLY` drops them. Source cannot name them, so they cannot be
  hidden or cited. -/
  picked : List CitedFact := []

/-- The facts of a leaf with these citations, by the shared retention rule
(`LeafScope.select`): the citations, then the facts `USE` made usable that are not
cited and the `PICK` bodies, which `ONLY` drops, then the domain formulas, which it
keeps. `PICK` bodies and domain formulas come last, so that dropping them keeps the
positions of the other facts. Source cannot cite a `PICK` body or a domain formula,
so comparing them with the citations removes nothing. -/
private def Scope.usable (scope : Scope) (only : Bool) (cited : List CitedFact) :
    List CitedFact :=
  LeafScope.select (·.1) only cited
    (scope.facts.map (·, .context) ++ scope.picked.map (·, .context) ++
      scope.domains.map (·, .declaration))

/-- Apply a `USE` or `HIDE` directive. `USE ONLY` first drops the usable facts
but keeps the usable definitions. Hiding a name that is not usable has no
effect. Each name must resolve where the directive appears. `HIDE` cannot
name a hypothesis. -/
private def Scope.apply (scope : Scope) (names : Names) (directive : Directive) :
    Except Diagnostic Scope := do
  let citations := match directive with
    | .use _ citations | .hide citations => citations
  if citations.facts.isEmpty && citations.defs.isEmpty then throw (.unsupportedCitation names.unit)
  let facts ← citations.facts.mapM names.fact
  let defs ← citations.defs.mapM names.definition
  match directive with
  | .use only _ =>
    let kept := if only then [] else scope.facts
    return {
      facts := facts.foldl (fun usable fact =>
        if usable.any (·.1 == fact.1) then usable else usable ++ [fact]) kept
      defs := (scope.defs ++ defs).eraseDups
      domains := scope.domains
      picked := if only then [] else scope.picked }
  | .hide _ =>
    -- SANY accepts only theorem, assumption and step names as hidden facts.
    if facts.any (fun fact => fact.1 matches .hypothesis _) then
      throw (.unsupportedCitation names.unit)
    -- A named `SUFFICES ASSUME NEW` step's own name in its proof (`Names.sealed`).
    if citations.facts.any fun citation => match LeafScope.Name.ofCitation citation with
        | some (.step level label) => names.sealed.contains ⟨level, label⟩
        | _ => false then
      throw (.unsupportedCitation names.unit)
    return {
      facts := scope.facts.filter fun fact => !facts.any (·.1 == fact.1)
      defs := scope.defs.filter fun definition => !defs.contains definition
      domains := scope.domains
      picked := scope.picked }

private def resolveLeaf (names : Names) (scope : Scope)
    (views : List Nat → List (Nat × List Nat) → LeafViews) :
    Option Proof → Except Diagnostic (Unresolved × Usable × LeafViews)
  | none => pure (.missing, .empty, .empty)
  | some .omitted => pure (.omitted, .empty, .empty)
  | some .obvious =>
    let defs := scope.defs.eraseDups
    let facts := scope.usable false []
    pure (.obvious, ⟨facts.map (·.1), defs.map (·.1)⟩,
      views (defs.map (·.2)) (facts.map (·.2)))
  | some (.steps ..) => throw (.unsupportedProof names.unit)
  | some (.byFacts only citations) => do
    if citations.facts.isEmpty && citations.defs.isEmpty then
      throw (.unsupportedCitation names.unit)
    let cited ← citations.facts.mapM names.leafFact
    let listed := (← citations.defs.mapM names.definition).eraseDups
    -- `ONLY` drops the facts made usable by `USE`, but not the usable definitions.
    let facts := scope.usable only cited
    let defs := (listed ++ scope.defs).eraseDups
    return (.byFacts only (cited.map (·.1)) (listed.map (·.1)),
      ⟨facts.map (·.1), defs.map (·.1)⟩, views (defs.map (·.2)) (facts.map (·.2)))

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

/-- Scope a proof. A child proof starts from the enclosing block's visible
steps and usable scope at its assertion. Its own steps and directives do not
reach the following steps, which continue from the enclosing state. -/
private def resolveProof (lowerGoal : Nat → Except Diagnostic Proposition)
    (names : List (StepName × Nat) → Names)
    (views : Nat → List Nat → List (Nat × List Nat) → LeafViews)
    (goal : Nat) (visible : List (StepName × Nat)) (scope : Scope) :
    ProofPlan → Except Diagnostic FormulaProof
  | .leaf source => do
    let (status, usable, leafViews) ← resolveLeaf (names visible) scope (views goal) source
    return .leaf status usable leafViews
  | .step name index proof rest => do
    let asserted ← lowerGoal index
    let child ← resolveProof lowerGoal names views index visible scope proof
    let tail ← resolveProof lowerGoal names views goal ((name, index) :: visible) scope rest
    return .step name asserted child tail
  | .directive directive rest => do
    resolveProof lowerGoal names views goal visible (← scope.apply (names visible) directive) rest
  | .witness membership instantiated rest => do
    -- TLA+2 §7.5.6: the domain formula must follow from the usable facts, as
    -- an `OBVIOUS` leaf. As in tlapm, it does not become usable afterwards.
    let domainFormula ← lowerGoal membership
    let instantiatedGoal ← lowerGoal instantiated
    let (status, usable, leafViews) ←
      resolveLeaf (names visible) scope (views membership) (some .obvious)
    let shape := views goal (scope.defs.eraseDups.map (·.2)) [(membership, [])]
    let tail ← resolveProof lowerGoal names views instantiated visible scope rest
    return .witness domainFormula (.leaf status usable leafViews) shape instantiatedGoal tail
  | .suffices sufficient membership reduced proof rest => do
    -- TLA+2 §7.4.4: the assertion is usable in the step's proof. After it, the
    -- domain formula of `NEW x \in S` is usable and `P` is the goal. tlapm
    -- (`Proof.Gen`, `Suffices`) does the same.
    let sufficientFormula ← lowerGoal sufficient
    let domainFormula ← lowerGoal membership
    let reducedGoal ← lowerGoal reduced
    let justification ← resolveProof lowerGoal names views goal visible
      { scope with facts := scope.facts ++ [(.sufficient sufficient, sufficient, [])] } proof
    let tail ← resolveProof lowerGoal names views reduced visible
      { scope with domains := scope.domains ++ [(.domain sufficient, membership, [])] } rest
    return .suffices sufficientFormula justification domainFormula reducedGoal sufficient tail
  | .namedSuffices name sufficient membership reduced proof rest => do
    -- TLA+2 §§7.4.4, 7.6.2 and pinned tlapm (`tests/semantics/tla-named-suffices-new`): in the
    -- step's proof `\A x \in S : P` is usable as for the unnamed step, except under `ONLY`,
    -- and the step's name also cites it (tlapm's sequent `ASSUME NEW x \in S PROVE P`), there and
    -- in the blocks nested in it; `HIDE` cannot name it. After the step, and in the blocks nested
    -- there, the domain formula is a declaration domain, as for the unnamed step, and the name
    -- denotes `TRUE`, the conjunction of no ordinary assumptions, which is refused
    -- (`vacuousStepCitation`). Neither reaches the enclosing block. The result is the unnamed
    -- step's `FormulaProof`, so the same certificate rule applies.
    let sufficientFormula ← lowerGoal sufficient
    let domainFormula ← lowerGoal membership
    let reducedGoal ← lowerGoal reduced
    let fact : CitedFact := (.sufficient sufficient, sufficient, [])
    let citing := fun (visible : List (StepName × Nat)) =>
      let inScope := names visible
      { inScope with cases := (name, fact) :: inScope.cases, sealed := name :: inScope.sealed }
    let justification ← resolveProof lowerGoal citing views goal visible
      { scope with facts := scope.facts ++ [fact] } proof
    let after := fun (visible : List (StepName × Nat)) =>
      let inScope := names visible
      { inScope with vacuous := name :: inScope.vacuous }
    let tail ← resolveProof lowerGoal after views reduced visible
      { scope with domains := scope.domains ++ [(.domain sufficient, membership, [])] } rest
    return .suffices sufficientFormula justification domainFormula reducedGoal sufficient tail
  | .declare membership reduced rest => do
    -- A later `NEW xᵢ \in Sᵢ` of an unnamed `SUFFICES` with several `NEW`s (pinned tlapm,
    -- `tests/semantics/tla-suffices-new-telescope`): its domain formula is usable in the rest of
    -- the block, after the earlier ones and under `ONLY` as well, as for the first `NEW`.
    let domainFormula ← lowerGoal membership
    let reducedGoal ← lowerGoal reduced
    let tail ← resolveProof lowerGoal names views reduced visible
      { scope with domains := scope.domains ++ [(.domain membership, membership, [])] } rest
    return .declare domainFormula reducedGoal membership tail
  | .assume premise reduced rest => do
    -- An assumption `Hᵢ` of an unnamed `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` (pinned
    -- tlapm, `tests/semantics/tla-suffices-new-assumptions`): in the rest of the block, and the
    -- blocks nested in it, `Hᵢ` is its own fact after the earlier ones, usable except under
    -- `ONLY` and named by no citation. It does not reach the enclosing block.
    let premiseFormula ← lowerGoal premise
    let reducedGoal ← lowerGoal reduced
    let tail ← resolveProof lowerGoal names views reduced visible
      { scope with facts := scope.facts ++ [(.component premise, premise, [])] } rest
    return .assume premiseFormula reducedGoal premise tail
  | .take membership reduced rest => do
    -- TLA+2 §7.5.5 and tlapm (`Proof.Simplify`, `Take`): the domain formula is
    -- known and usable in the rest of the block, under `ONLY` as well, and the
    -- reduced goal is the current goal there.
    let domainFormula ← lowerGoal membership
    let reducedGoal ← lowerGoal reduced
    let shape := views goal (scope.defs.eraseDups.map (·.2)) [(membership, [])]
    let tail ← resolveProof lowerGoal names views reduced visible
      { scope with domains := scope.domains ++ [(.domain membership, membership, [])] } rest
    return .take domainFormula shape reducedGoal membership tail
  | .pick existential membership instantiated proof rest => do
    -- TLA+2 §7.4.5 and tlapm (`Proof.Simplify`, `Pick`): the step's proof
    -- proves `\E x \in S : P` from the state before the step. In the rest of
    -- the block the domain formula is known and usable, under `ONLY` as well,
    -- and the body of the unnamed step is known and usable except under
    -- `ONLY`. The current goal is unchanged, and the existential itself does
    -- not become usable.
    let existentialFormula ← lowerGoal existential
    let domainFormula ← lowerGoal membership
    let instantiatedFormula ← lowerGoal instantiated
    let justification ← resolveProof lowerGoal names views existential visible scope proof
    let tail ← resolveProof lowerGoal names views goal visible
      { scope with
        domains := scope.domains ++ [(.domain existential, membership, [])]
        picked := scope.picked ++ [(.picked existential, instantiated, [])] } rest
    return .pick existentialFormula justification domainFormula instantiatedFormula existential
      tail
  | .have antecedent fact reduced rest => do
    -- TLA+2 §7.5.4 and tlapm (`Proof.Simplify`, `Have`): the step is
    -- `SUFFICES ASSUME F PROVE G` whose implicit proof is `BY ONLY` the
    -- assumption, so `F` must follow from `H` alone, with the usable definitions
    -- and the domain formulas in scope. In the rest of the block `G` is the
    -- goal and `F` is known and usable, except under `ONLY`. `H` does not
    -- become usable.
    let antecedentFormula ← lowerGoal antecedent
    let factFormula ← lowerGoal fact
    let reducedGoal ← lowerGoal reduced
    let facts := scope.usable true [(.antecedent fact, antecedent, [])]
    let defs := scope.defs.eraseDups
    let justification : FormulaProof := .leaf (.byFacts true [.antecedent fact])
      ⟨facts.map (·.1), defs.map (·.1)⟩ (views fact (defs.map (·.2)) (facts.map (·.2)))
    let tail ← resolveProof lowerGoal names views reduced visible
      { scope with facts := scope.facts ++ [(.had fact, fact, [])] } rest
    return .have antecedentFormula factFormula justification reducedGoal fact tail
  | .namedHave .. =>
    -- `project` produces a named `HAVE` only for `prepareProofWith`.
    throw (.unsupportedHave (names visible).unit)
  | .namedSufficesFormula .. | .namedSufficesSequent .. | .sufficesComponents .. =>
    -- `project` produces a named `SUFFICES`, and an unnamed one with several assumptions, only
    -- for `prepareProofWith`.
    throw (.unsupportedSuffices (names visible).unit)
  | .caseOf name condition proof rest => do
    -- TLA+2 §§7.4.1–2 and tlapm (`Proof.Simplify`, `Pcase`): the step is
    -- `ASSUME P PROVE G`. As tlapm does for a named assertion (`Proof.Gen`,
    -- `prove_assertion`), its proof can use `P` only by citing the step's own
    -- name, which `BY ONLY` keeps. After the step the name cites the branch,
    -- and `P` is not usable.
    let conditionFormula ← lowerGoal condition
    let citing := fun (fact : CitedFact) (visible : List (StepName × Nat)) =>
      let inScope := names visible
      { inScope with cases := (name, fact) :: inScope.cases }
    let justification ← resolveProof lowerGoal (citing (.caseCondition condition, condition, []))
      views goal visible scope proof
    let tail ← resolveProof lowerGoal (citing (.branch condition, condition, [])) views goal
      visible scope rest
    return .caseOf conditionFormula condition justification tail
  | .sufficesFormula formula proof rest => do
    -- TLA+2 §7.4.4 and tlapm (`Proof.Gen`, `Suffices`): `F` is known and usable
    -- in the step's proof, which proves the current goal. As for every usable
    -- fact, `ONLY` drops it. The rest of the block proves `F` from the state
    -- before the step, where `F` is not a fact.
    let formulaGoal ← lowerGoal formula
    let justification ← resolveProof lowerGoal names views goal visible
      { scope with facts := scope.facts ++ [(.sufficient formula, formula, [])] } proof
    let tail ← resolveProof lowerGoal names views formula visible scope rest
    return .sufficesFormula formulaGoal justification formula tail
  | .sufficesSequent premise conclusion proof rest => do
    -- TLA+2 §7.4.4 and tlapm (`Proof.Gen`, `Suffices`): the sequent
    -- `ASSUME H PROVE F` is known and usable in the step's proof, which proves
    -- the current goal. `ONLY` drops it. After the step, `F` is the current goal
    -- and `H`, an assumption of an unnamed step, is known and usable, except
    -- under `ONLY`. Neither reaches the enclosing block.
    let premiseFormula ← lowerGoal premise
    let conclusionGoal ← lowerGoal conclusion
    let justification ← resolveProof lowerGoal names views goal visible
      { scope with facts := scope.facts ++ [(.sufficient conclusion, conclusion, [premise])] }
      proof
    let tail ← resolveProof lowerGoal names views conclusion visible
      { scope with facts := scope.facts ++ [(.assumed conclusion, premise, [])] } rest
    return .sufficesSequent premiseFormula conclusionGoal justification conclusion tail

-- The parser converts numeric levels to Nat. SANY resolves a padded reference
-- such as <01>a differently from <1>a, so require canonical spellings here.
private def checkLevelSpellings (source : String) : Except Diagnostic Unit := do
  let tokens ← (Surface.Parser.tokenize source).mapError .parse
  for token in tokens do
    if token.kind == .step || token.kind == .stepRef then
      if token.text.startsWith "<0" && token.text.toList[2]?.any Char.isDigit then
        throw (.noncanonicalProofLevel token.span)

/-- The nullary-definition projection that `prepare` resolves (TLA+2 §4.1). Each
assumption and theorem statement is a definition whose name is the statement's
name, or a generated name that source cannot write. Proofs and the difference
between ASSUME and THEOREM are not in `module`. `goals` maps each statement's
source unit to the projected unit of its goal definition. -/
public structure StatementView where
  module : Surface.Module
  goals : List (Nat × Nat)

/-- `prepareWithView`, with `instances` passed to `project` and the kept
`INSTANCE` definitions returned. -/
private def prepareProjected (source : String) (maxDepth : Nat) (instances : Bool) :
    Except Diagnostic (Context × StatementView × List InstanceDeclaration) := do
  let parsed ← (Surface.Parser.parseModule source).mapError .parse
  let (projected, plans, definitions, directives, declarations) ← project parsed instances
  if plans.any (fun plan => match plan.kind with
      | .theoremDecl (.leaf _) | .assumption => false
      | _ => true) then
    checkLevelSpellings source
  let registry ← (Resolution.resolveWith .levelSyntax
    [(parsed.name, .parsed projected [])] parsed.name).mapError .resolution
  let levels ← (Levels.check registry).mapError .levels
  -- An `INSTANCE` namespace is not in the projection, so its name must not be
  -- bound there either.
  for declaration in declarations do
    if ((registry.moduleAt parsed.name).bind (·.bindingAt (.ident declaration.name))).isSome then
      throw (.nameConflict declaration.unit declaration.name)
  let views := leafViews registry maxDepth (definitions.map (·.projected))
  let definitionsBefore (unit : Nat) : List (Ident × Nat × Nat) :=
    definitions.filterMap fun definition => do
      let name ← definition.name
      if definition.unit < unit then some (name, definition.unit, definition.projected) else none
  let mut known : List (Ident × CitedFact) := []
  let mut assumptions : List Assumption := []
  let mut theorems : List TheoremStatement := []
  -- Module-level directives apply to the following statements in source order.
  let mut moduleScope : Scope := {}
  let mut pending : List (Nat × Directive) := directives
  for plan in plans do
    for (unit, directive) in pending.takeWhile (·.1 < plan.unit) do
      moduleScope ←
        moduleScope.apply
          ⟨unit, none, [], known, definitionsBefore unit, [], [], [], 0, [], []⟩ directive
    pending := pending.dropWhile (·.1 < plan.unit)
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
        let names := fun visible =>
          ({ unit := plan.unit, owner := plan.name, hypotheses := plan.hypotheses, known,
             definitions := definitionsBefore plan.unit, visible, goal := plan.goal,
             instances := (declarations.filter (·.unit < plan.unit)).map (·.name) } : Names)
        let proof ← resolveProof (lower registry levels maxDepth) names views
          plan.goal [] moduleScope proof
        theorems := ⟨plan.unit, plan.name, hypotheses, goal, proof⟩ :: theorems
        pure (.theoremDecl plan.unit, plan.goal, plan.hypotheses.map (·.1))
    if let some name := plan.name then
      known := (name, fact) :: known
  -- Directives after the last statement affect nothing, but their names must resolve.
  for (unit, directive) in pending do
    moduleScope ←
      moduleScope.apply
        ⟨unit, none, [], known, definitionsBefore unit, [], [], [], 0, [], []⟩ directive
  return (⟨assumptions.reverse, theorems.reverse⟩,
    ⟨projected, plans.map fun plan => (plan.unit, plan.goal)⟩, declarations)

/-- `prepare`, also returning the projection its obligations were lowered from,
so that binding identities in the obligations are those of `view.module`. -/
public def prepareWithView (source : String) (maxDepth : Nat := 64) :
    Except Diagnostic (Context × StatementView) := do
  let (context, view, _) ← prepareProjected source maxDepth false
  return (context, view)

/-- Opt-in: `prepareWithView` for a module that may also contain named nullary
`INSTANCE` definitions. They are returned and kept out of the projection, so
`view.module` has the binding identities of a module without them. A `BY` leaf
of a later statement can cite `P!…!Q!T` with `P` such a namespace, recorded as
`FactRef.instanceTheorem`. The exact checker certifies nothing from that
citation. Without INSTANCE definitions and such citations the result is that
of `prepareWithView`. -/
public def prepareWithInstances (source : String) (maxDepth : Nat := 64) :
    Except Diagnostic (Context × StatementView × List InstanceDeclaration) :=
  prepareProjected source maxDepth true

/-- Prepare obligations for a single parsed source module. Source proof text
is scoped here and can be passed to the separate exact checker. -/
public def prepare (source : String) (maxDepth : Nat := 64) : Except Diagnostic Context :=
  Prod.fst <$> prepareWithView source maxDepth

/-! ### Opt-in lowering profiles

`prepare` lowers with no primitives and refuses `EXTENDS` and theorem-level `NEW`. A
backend whose terms have primitives (the pinned `Integers`, say) still needs this front
end's projection, name resolution and leaf scoping (`Names`, `Scope`, `resolveLeaf`, and
the shared `LeafScope` rules), not a copy of them. `prepareLeafWith` runs exactly those
for one theorem's proof leaf, under a `LoweringProfile` that supplies the pinned modules
`EXTENDS` may name and the lowering of each projected formula into the backend's terms.
`prepareProofWith` does the same for a proof of labelled assertion steps, unnamed
`SUFFICES F` steps and unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` steps with ordinary
assumptions, among others, scoping step names, assertions and assumptions as `prepare` does.
Both return what each leaf may use, as data; they check no
evidence, and they certify nothing. `prepare` and its diagnostics are unchanged. -/

/-- The modules `EXTENDS` may name, bound to their pinned module identities (`imports`),
the signature inputs they resolve against (`inputs`), and the lowering of a nullary
projected definition (`lower`), which must also check its level. -/
public structure LoweringProfile (α : Type) where
  imports : Resolution.ImportMap
  inputs : Resolution.Registry
  resolution : Resolution.Profile := .core
  lower : CheckedRegistry → (maxDepth : Nat) → BindingId → Except String α

/-- A fact of the theorem's context: how a leaf can cite it (`ref`; an unlabelled
hypothesis cannot be cited), how it is retained (`origin`), and its lowered formula. -/
public structure ProfiledFact (α : Type) where
  ref : Option FactRef
  origin : LeafScope.Origin
  formula : α

/-- One leaf of the theorem `name`, resolved by this front end under a profile.
`context` is the theorem's context in source order: the module assumptions before it,
then its `NEW` domain formulas and hypotheses as written. `status` is the leaf as
`resolveLeaf` reads it (its citations), and `usable` the facts `Scope.usable` keeps for
it (citations first, then retained facts, as for the exact checker). -/
public structure ProfiledLeaf (α : Type) where
  name : Surface.Ident
  context : List (ProfiledFact α)
  goal : α
  status : Unresolved
  usable : List FactRef

/-- A proof of the theorem's goal resolved under a profile: a leaf, or a labelled assertion
step `name. formula` with its own proof, followed by the rest of its block. `USE` and `HIDE`
steps are applied while resolving and leave no node. Each leaf is as in `ProfiledLeaf`:
`status` is the leaf as `resolveLeaf` reads it, and `usable` the facts `Scope.usable` keeps
for it, citations first.

The scope is lexical, as in `prepare`. The leaves of a step's proof can cite the steps of
enclosing blocks that precede it, but not the step itself; the rest of the block can also
cite the step, but not the steps inside its proof. `USE` and `HIDE` inside a step's proof do
not reach the rest of the block. A step is only a name here: a client that uses its formula
as a fact must also certify the step's proof (`FactRef.step`).

An unnamed `SUFFICES F` (`sufficesFormula`) is scoped as `prepare` scopes it (TLA+2 §7.4.4):
its justification proves the current goal with `F` as a further usable fact
(`FactRef.sufficient unit`), which `ONLY` drops and no citation names; the rest of the block
proves `F` from the scope before the step, where `F` is not a fact. Neither is a result: a
client that admits the step must certify both.

An unnamed `SUFFICES ASSUME H PROVE F` with one ordinary assumption (`sufficesSequent`) is
scoped as `prepare` scopes it (TLA+2 §7.4.4; tlapm `Proof.Gen`, `Suffices`): its
justification proves the current goal with the sequent `ASSUME H PROVE F` as a further usable
fact (`FactRef.sufficient unit`), and the rest of the block proves `F` with `H` as a further
usable fact (`FactRef.assumed unit`). `ONLY` drops both and no citation names either; neither
reaches the enclosing block. The sequent is not a formula: the front end returns `H` and `F`,
and a client builds its own reading of the sequent and certifies both parts.

An unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` with `k ≥ 2` ordinary assumptions
(`sufficesComponents`), which `prepare` refuses, is scoped as tlapm reads it (TLA+2 §7.4.4; tlapm
`Proof.Gen.prove_assertion`, checked against the pinned tlapm in
`tests/semantics/tla-sequent-components`). Its justification is that of the one-assumption step:
the sequent is usable (`FactRef.sufficient unit`, keyed by the unit of `F`), `ONLY` drops it, and
no `Hᵢ` is a fact there or in a block nested in it. In the rest of the block, which proves `F`,
each `Hᵢ` is its own usable fact, the **component** `FactRef.component key`, keyed by the `Hᵢ`'s
own projected unit: the keys of one step are distinct, distinct from every other step's, and
fixed by the source up to the step. `ONLY` drops the components, no citation names them, so no
source can select one without the others, and they reach the blocks nested in the rest of the
block but not the enclosing block or a later sibling. The one-assumption step keeps
`sufficesSequent`, its key `FactRef.assumed` and the exact checker's reading of it.

A named `CASE P` step `<n>l` (`caseOf`) is scoped as `prepare` scopes it (TLA+2 §7.4.2;
tlapm `Proof.Simplify` reads it as `ASSUME P PROVE G` for the current goal `G`, and
`Proof.Gen.prove_assertion`/`use_assertion` hide a named step's assumption and judgment):
its proof proves `G`, and there `<n>l` cites `P` (`FactRef.caseCondition unit`), which is
usable only when cited. After the step, `<n>l` cites the judgment `ASSUME P PROVE G`
(`FactRef.branch unit`), again only when cited, in the rest of the block and in the blocks
nested in it. The rest of the block keeps the goal `G`. Neither reaches the enclosing block.
The front end returns `P` and no judgment: a client builds its own reading of the branch and
certifies the step's proof. Nothing here checks that the cases are exhaustive; in TLA+ that
is an obligation of the leaf that uses the branches (tlapm sends the branches to the back
end as facts of the `QED` obligation). An unnamed `CASE` is refused by the projection
(`Diagnostic.unsupportedCase`).

An unnamed `HAVE F` on a current goal written `H => G` (`have`) is scoped as `prepare` scopes
it (TLA+2 §7.5.4; tlapm `Proof.Simplify`, `Have`, which generates the unnamed
`SUFFICES ASSUME F PROVE G` with a `BY ONLY` proof). The step takes no proof in source. Its
implicit proof is the leaf `prepare` generates: `BY ONLY` the antecedent `H`
(`FactRef.antecedent unit`), with the domain formulas in scope, proving `F`. The rest of the
block proves `G` with `F` as a further usable fact (`FactRef.had unit`), which `ONLY` drops
and no citation names. `H` is not a fact of the rest of the block, and neither reaches the
enclosing block. A goal not written `H => G` is refused by the projection
(`Diagnostic.unsupportedHave`).

A named `<n>l. HAVE F` on such a goal (`namedHave`) is the named
`SUFFICES ASSUME F PROVE G` tlapm generates for it, with the reference's own implicit proof:
`BY ONLY <n>l`, where `<n>l` cites the step's sequent `ASSUME F PROVE G`
(`FactRef.step`), with the domain formulas in scope, proving the current goal `H => G`. In
the rest of the block, which proves `G`, `<n>l` cites `F` (TLA+2 §7.6.2: after a `SUFFICES`
step its name denotes its assumption), and only a citation of `<n>l` or an active `USE <n>l`
(which `HIDE <n>l` revokes and `ONLY` ignores) makes `F` usable, as for any labelled step;
plain `BY` alone does not. `H` is a fact nowhere. `prepare` still refuses a named `HAVE`.

A named `<n>l. SUFFICES F` for a formula `F` (`namedSufficesFormula`) is scoped as tlapm reads
it (TLA+2 §§7.4.4, 7.6.2; tlapm `Proof.Gen.prove_assertion ~suffices:true`, checked against the
pinned tlapm in `tests/semantics/tla-suffices-scope`). Its justification proves the current
goal with `F` usable exactly as for the unnamed step (`FactRef.sufficient unit`, which `ONLY`
drops), and there `<n>l` also cites that same fact, so `BY ONLY <n>l` keeps it; a nested
proof of the justification inherits both. The rest of the block proves `F` from the scope
before the step. There the reference reads `<n>l` as the assumptions of `F`, which are none
(`TRUE`); the front end gives the rest of the block no name, so a citation, `USE` or `HIDE` of
`<n>l` there, or in a later or enclosing block, is `stepNotInScope`. `prepare` still refuses
a named `SUFFICES F`.

A named `<n>l. SUFFICES ASSUME H₁, …, Hₖ PROVE F` with ordinary formula assumptions
(`namedSufficesSequent`) is scoped as tlapm reads it, which the label decides on each side
separately (TLA+2 §§7.4.4, 7.6.2; tlapm `Proof.Gen`, checked against the pinned tlapm in
`tests/semantics/tla-sequent-scope` for one assumption and `tla-sequent-assumptions` for two).
Its justification proves the current goal with the sequent `ASSUME H₁, …, Hₖ PROVE F` usable
exactly as for the unnamed step (`FactRef.sufficient unit`, which `ONLY` drops), and there
`<n>l` also cites that same sequent, so `BY ONLY <n>l` keeps it; no `Hᵢ` is a fact there, and
a nested proof of the justification inherits both. The rest of the block proves `F`, and there
`<n>l` denotes the conjunction of the assumptions (`H` for one), one fact: unlike the unnamed
step, no `Hᵢ` is usable uncited or on its own. Only a citation of `<n>l` or an active
`USE <n>l` (which `HIDE <n>l` revokes and `ONLY` ignores) makes it usable, as for a labelled
step (`FactRef.step`), in the rest of the block and in the blocks nested in it. Neither
reaches the enclosing block, where `<n>l` is `stepNotInScope`. A named `SUFFICES ASSUME` with
`NEW` or a labelled assumption is still refused (`unsupportedSuffices`, `unsupportedLabel`), as
is an unnamed one, and `prepare` still refuses every named `SUFFICES ASSUME`. -/
public inductive ProfiledProof (α : Type) where
  | leaf (status : Unresolved) (usable : List FactRef)
  | step (name : StepName) (formula : α) (proof rest : ProfiledProof α)
  /-- `SUFFICES F`, `F` projected at `unit` and lowered to `formula`. -/
  | sufficesFormula (unit : Nat) (formula : α) (justification rest : ProfiledProof α)
  /-- `SUFFICES ASSUME H PROVE F` with one ordinary assumption `H`, `F` projected at `unit`,
  `H` and `F` lowered to `premise` and `conclusion` separately. -/
  | sufficesSequent (unit : Nat) (premise conclusion : α) (justification rest : ProfiledProof α)
  /-- `SUFFICES ASSUME H₁, …, Hₖ PROVE F`, unnamed, with `k ≥ 2` ordinary assumptions, `F`
  projected at `unit`. `premises` pairs each `Hᵢ`'s key, its projected unit, with its lowering,
  in source order, and `conclusion` is `F` lowered. In `justification` the sequent is usable
  (`FactRef.sufficient unit`), except under `ONLY`, and no `Hᵢ` is a fact. In `rest`, which proves
  `F`, each `Hᵢ` is its own fact (`FactRef.component key`), usable except under `ONLY` and named
  by no citation, there and in the blocks nested in it. -/
  | sufficesComponents (unit : Nat) (premises : List (Nat × α)) (conclusion : α)
      (justification rest : ProfiledProof α)
  /-- The named `CASE P` step `name`, `P` projected at `unit` and lowered to `condition`, with
  its proof of the current goal, then the rest of the block. -/
  | caseOf (name : StepName) (unit : Nat) (condition : α) (proof rest : ProfiledProof α)
  /-- The unnamed `HAVE F` step on the current goal `H => G`, `F` projected at `unit`, with `H`,
  `F` and `G` lowered separately to `antecedent`, `fact` and `conclusion`. `justification` is
  the step's implicit `BY ONLY` leaf, as `prepare` generates it, and `rest` the rest of the
  block, which proves `G`. -/
  | «have» (unit : Nat) (antecedent fact conclusion : α) (justification rest : ProfiledProof α)
  /-- The named `HAVE F` step `name` on the current goal `H => G`, with `F` projected at `unit`
  and `H`, `F` and `G` lowered as for `have`. `justification` is the step's implicit
  `BY ONLY name` leaf, in which `name` cites the step's sequent `ASSUME F PROVE G`, and `rest`
  the rest of the block, which proves `G` and in which `name` cites `F`. -/
  | namedHave (name : StepName) (unit : Nat) (antecedent fact conclusion : α)
      (justification rest : ProfiledProof α)
  /-- The named `SUFFICES F` step `name`, `F` projected at `unit` and lowered to `formula`, as
  `sufficesFormula`, except that in `justification` the name `name` also cites `F`
  (`FactRef.sufficient unit`). In `rest` the name cites nothing. -/
  | namedSufficesFormula (name : StepName) (unit : Nat) (formula : α)
      (justification rest : ProfiledProof α)
  /-- The named `SUFFICES ASSUME H₁, …, Hₖ PROVE F` step `name` with ordinary formula
  assumptions, `F` projected at `unit`, each `Hᵢ` and `F` lowered separately to `premises` and
  `conclusion`. In `justification` the name `name` also cites the sequent
  (`FactRef.sufficient unit`), and no `Hᵢ` is a fact. In `rest`, which proves `F`, the name
  cites the conjunction of the assumptions (`FactRef.step name`; `H` for one assumption), which
  is usable only when cited or `USE`d, and no `Hᵢ` is a fact on its own. -/
  | namedSufficesSequent (name : StepName) (unit : Nat) (premises : List α) (conclusion : α)
      (justification rest : ProfiledProof α)

/-- The theorem `name` with its context (as in `ProfiledLeaf`), its goal and its proof. -/
public structure ProfiledTheorem (α : Type) where
  name : Surface.Ident
  context : List (ProfiledFact α)
  goal : α
  proof : ProfiledProof α

public inductive ProfileDiagnostic where
  | frontEnd (error : Diagnostic)
  | missingTheorem (name : Surface.Ident)
  /-- A theorem whose proof is not a single leaf. -/
  | structuredProof (unit : Nat)
  /-- An operator definition before the theorem, at a source unit. Lowering expands
  definitions, so the backend's terms would unfold it whether or not the leaf says `DEF`;
  a profile has no folded view, so it refuses the module instead. -/
  | definitionInScope (unit : Nat)
  | lowering (unit : Nat) (message : String)
  /-- A proof step that `prepareProofWith` does not resolve: anything but a labelled
  assertion, a named or unnamed `SUFFICES F` for a formula `F`, an unnamed
  `SUFFICES ASSUME H₁, …, Hₖ PROVE F` with ordinary assumptions, named or not, a named
  `CASE P`, a named or unnamed `HAVE F`, `USE`, `HIDE` and `QED` (`SUFFICES ASSUME NEW`,
  `TAKE`, `WITNESS`, `PICK`), in the theorem at this source unit. -/
  | unsupportedStep (unit : Nat)
  deriving Repr

/-- The shared part of `prepareLeafWith` and `prepareProofWith`: project the module up to
the theorem `name`, lower its context and goal, and resolve its proof plan with `resolve`,
given the lowering, the theorem's names and its scope at the start of the proof. -/
private def prepareTheoremWith {α β : Type} (profile : LoweringProfile α) (source : String)
    (name : Surface.Ident) (maxDepth : Nat) (leafOnly : Bool)
    (resolve : (Nat → Except ProfileDiagnostic α) → Names → Scope → ProofPlan →
      Except ProfileDiagnostic β) :
    Except ProfileDiagnostic (List (ProfiledFact α) × α × β) := do
  let parsed ← (Surface.Parser.parseModule source).mapError (.frontEnd ∘ .parse)
  let some target := parsed.units.findIdx? (fun
      | .theoremDecl ⟨some named, _, _⟩ => named == name
      | _ => false)
    | throw (.missingTheorem name)
  if leafOnly then
    if let some (.theoremDecl ⟨_, _, some (.steps ..)⟩) := parsed.units[target]? then
      throw (.structuredProof target)
  let prefixModule := { parsed with units := parsed.units.take (target + 1) }
  let (projected, plans, definitions, directives, _) ←
    (project prefixModule false (profile.imports.map (·.1)) (some name) !leafOnly).mapError
      .frontEnd
  if let some definition := definitions.head? then throw (.definitionInScope definition.unit)
  let registry ← (Resolution.resolveWith profile.resolution
    ((parsed.name, .parsed projected profile.imports) :: profile.inputs)
    parsed.name).mapError (.frontEnd ∘ .resolution)
  let lower (unit : Nat) : Except ProfileDiagnostic α :=
    (profile.lower registry maxDepth (.declared ⟨registry.root, [.unit unit]⟩)).mapError
      (.lowering unit)
  let mut known : List (Ident × CitedFact) := []
  let mut context : List (ProfiledFact α) := []
  let mut moduleScope : Scope := {}
  let mut pending : List (Nat × Directive) := directives
  for plan in plans do
    for (unit, directive) in pending.takeWhile (·.1 < plan.unit) do
      moduleScope ← (moduleScope.apply ⟨unit, none, [], known, [], [], [], [], 0, [], []⟩
        directive).mapError .frontEnd
    pending := pending.dropWhile (·.1 < plan.unit)
    match plan.kind with
    | .assumption =>
      context := context ++ [⟨some (.assumption plan.unit), .assumption plan.name,
        ← lower plan.goal⟩]
      if let some named := plan.name then
        known := (named, (.assumption plan.unit, plan.goal, [])) :: known
    | .theoremDecl proof =>
      if plan.unit != target then
        if let some named := plan.name then
          known := (named, (.theoremDecl plan.unit, plan.goal, plan.hypotheses.map (·.1))) ::
            known
        continue
      -- A theorem with hypotheses or `NEW` declarations binds no name in the projection.
      if (!plan.hypotheses.isEmpty || !plan.domains.isEmpty) &&
          ((registry.moduleAt parsed.name).bind (·.bindingAt (.ident name))).isSome then
        throw (.frontEnd (.nameConflict plan.unit name))
      let names : Names :=
        { unit := plan.unit, owner := plan.name, hypotheses := plan.hypotheses,
          known := known, definitions := [], visible := [], goal := plan.goal }
      let scope := { moduleScope with
        domains := moduleScope.domains ++ plan.domains.map fun unit => (.domain unit, unit, []) }
      let resolved ← resolve lower names scope proof
      -- The theorem's own context in source order: domains and hypotheses by unit.
      let own :=
        (plan.domains.map fun unit => (unit, some (FactRef.domain unit), LeafScope.Origin.domain)) ++
        plan.hypotheses.map fun (unit, label) =>
          (unit, label.map FactRef.hypothesis, LeafScope.Origin.hypothesis label)
      let own ← (own.mergeSort (·.1 ≤ ·.1)).mapM fun (unit, ref, origin) => do
        return (⟨ref, origin, ← lower unit⟩ : ProfiledFact α)
      return (context ++ own, ← lower plan.goal, resolved)
  throw (.missingTheorem name)

/-- Resolve the proof leaf of the theorem `name` under `profile`.

* Only the units up to and including the theorem are projected, so its `NEW`
  constants are visible to nothing else. Only this theorem may declare `NEW c \in S`;
  `NEW` elsewhere, operator definitions, `INSTANCE` and `RECURSIVE` are refused.
* The proof must be one leaf (`BY`, `OBVIOUS`, `OMITTED` or missing). Its citations,
  module `USE`/`HIDE` and the `ONLY` rule are those of `prepare`. The `NEW` domain
  formulas are declaration domains: usable under `ONLY` and never cited.
* Earlier theorems are names a leaf can cite (as `FactRef.theoremDecl`); their proofs are
  not resolved and their statements are not lowered. Assumptions before the theorem are
  lowered as facts of its context.

The result is the input of a backend adapter, which decides which leaves it accepts and
binds its own evidence to them. -/
public def prepareLeafWith {α : Type} (profile : LoweringProfile α) (source : String)
    (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except ProfileDiagnostic (ProfiledLeaf α) := do
  let (context, goal, status, usable) ← prepareTheoremWith profile source name maxDepth true
    fun _ names scope plan => do
      let .leaf leaf := plan | throw (.structuredProof names.unit)
      let (status, usable, _) ←
        (resolveLeaf names scope (fun _ _ => .empty) leaf).mapError .frontEnd
      return (status, usable.facts)
  return ⟨name, context, goal, status, usable⟩

/-- Scope a proof plan under a profile, as `resolveProof` does for `prepare`: a step's proof
starts from the steps visible at the step and the usable scope there, and its own steps and
directives do not reach the rest of the block. -/
private def resolveProfiled {α : Type} (lower : Nat → Except ProfileDiagnostic α)
    (names : Names) (visible : List (StepName × Nat)) (scope : Scope) :
    ProofPlan → Except ProfileDiagnostic (ProfiledProof α)
  | .leaf source => do
    let (status, usable, _) ←
      (resolveLeaf { names with visible } scope (fun _ _ => .empty) source).mapError .frontEnd
    return .leaf status usable.facts
  | .step name index proof rest => do
    let formula ← lower index
    let child ← resolveProfiled lower names visible scope proof
    let tail ← resolveProfiled lower names ((name, index) :: visible) scope rest
    return .step name formula child tail
  | .directive directive rest => do
    let scope ← (scope.apply { names with visible } directive).mapError .frontEnd
    resolveProfiled lower names visible scope rest
  | .sufficesFormula unit proof rest => do
    -- As in `resolveProof`: `F` is usable in the justification, except under `ONLY`, and
    -- the rest of the block continues from the scope before the step.
    let formula ← lower unit
    let justification ← resolveProfiled lower names visible
      { scope with facts := scope.facts ++ [(.sufficient unit, unit, [])] } proof
    let tail ← resolveProfiled lower names visible scope rest
    return .sufficesFormula unit formula justification tail
  | .namedSufficesFormula name unit proof rest => do
    -- TLA+2 §§7.4.4, 7.6.2 and tlapm (`Proof.Gen.prove_assertion ~suffices:true`): as for the
    -- unnamed step, `F` is usable in the justification except under `ONLY`; there the step's
    -- name also cites it, as the name of a named `CASE` cites its condition. The rest of the
    -- block continues from the scope before the step, without the name.
    let formula ← lower unit
    let fact : CitedFact := (.sufficient unit, unit, [])
    let justification ← resolveProfiled lower { names with cases := (name, fact) :: names.cases }
      visible { scope with facts := scope.facts ++ [fact] } proof
    let tail ← resolveProfiled lower names visible scope rest
    return .namedSufficesFormula name unit formula justification tail
  | .sufficesSequent premise conclusion proof rest => do
    -- As in `resolveProof`: the sequent is usable in the justification and `H` in the rest
    -- of the block, each except under `ONLY`; neither reaches the enclosing block.
    let premiseFormula ← lower premise
    let conclusionFormula ← lower conclusion
    let justification ← resolveProfiled lower names visible
      { scope with facts := scope.facts ++ [(.sufficient conclusion, conclusion, [premise])] }
      proof
    let tail ← resolveProfiled lower names visible
      { scope with facts := scope.facts ++ [(.assumed conclusion, premise, [])] } rest
    return .sufficesSequent conclusion premiseFormula conclusionFormula justification tail
  | .sufficesComponents premises conclusion proof rest => do
    -- TLA+2 §7.4.4 and tlapm (`Proof.Gen.prove_assertion`): as for one assumption, the sequent
    -- is usable in the justification, except under `ONLY`, and no `Hᵢ` is a fact there. In the
    -- rest of the block, and the blocks nested in it, each `Hᵢ` is its own fact, keyed by its
    -- own projected unit, usable except under `ONLY` and named by no citation. Nothing reaches
    -- the enclosing block.
    let premiseFormulas ← premises.mapM lower
    let conclusionFormula ← lower conclusion
    let justification ← resolveProfiled lower names visible
      { scope with facts := scope.facts ++ [(.sufficient conclusion, conclusion, premises)] }
      proof
    let tail ← resolveProfiled lower names visible
      { scope with facts := scope.facts ++ premises.map fun premise =>
          ((.component premise, premise, []) : CitedFact) } rest
    return .sufficesComponents conclusion (premises.zip premiseFormulas) conclusionFormula
      justification tail
  | .namedSufficesSequent name premises conclusion denoted proof rest => do
    -- TLA+2 §§7.4.4, 7.6.2 and tlapm (`Proof.Gen`): in the justification the sequent is usable
    -- as for the unnamed step, except under `ONLY`, and the step's name also cites it, as the
    -- name of a named `CASE` cites its condition. In the rest of the block the name denotes the
    -- conjunction of the assumptions, which the reference hides behind it: as for a labelled
    -- step, it is usable only when cited or `USE`d, there and in the blocks nested in it, and no
    -- assumption is usable on its own. Neither reaches the enclosing block.
    let premiseFormulas ← premises.mapM lower
    let conclusionFormula ← lower conclusion
    let sequent : CitedFact := (.sufficient conclusion, conclusion, premises)
    let justification ←
      resolveProfiled lower { names with cases := (name, sequent) :: names.cases } visible
        { scope with facts := scope.facts ++ [sequent] } proof
    let tail ← resolveProfiled lower names ((name, denoted) :: visible) scope rest
    return .namedSufficesSequent name conclusion premiseFormulas conclusionFormula justification
      tail
  | .caseOf name condition proof rest => do
    -- As in `resolveProof`: inside the step's proof the step's name cites `P`, and after the
    -- step it cites the branch, each only when cited. The rest of the block keeps the goal.
    let conditionFormula ← lower condition
    let citing := fun (fact : CitedFact) => { names with cases := (name, fact) :: names.cases }
    let justification ← resolveProfiled lower (citing (.caseCondition condition, condition, []))
      visible scope proof
    let tail ←
      resolveProfiled lower (citing (.branch condition, condition, [])) visible scope rest
    return .caseOf name condition conditionFormula justification tail
  | .have antecedent fact reduced rest => do
    -- As in `resolveProof`: the implicit proof is `BY ONLY` the antecedent `H`, with the
    -- domain formulas in scope, proving `F`; the rest of the block proves `G` with `F` usable,
    -- except under `ONLY`. Neither reaches the enclosing block.
    let antecedentFormula ← lower antecedent
    let factFormula ← lower fact
    let conclusionFormula ← lower reduced
    let usable := scope.usable true [(.antecedent fact, antecedent, [])]
    let justification : ProfiledProof α :=
      .leaf (.byFacts true [.antecedent fact]) (usable.map (·.1))
    let tail ← resolveProfiled lower names visible
      { scope with facts := scope.facts ++ [(.had fact, fact, [])] } rest
    return .have fact antecedentFormula factFormula conclusionFormula justification tail
  | .namedHave name antecedent fact reduced rest => do
    -- TLA+2 §§7.5.4, 7.6.2 and tlapm (`Proof.Simplify`, `Have`; `Proof.Gen.prove_assertion`):
    -- the step is the named `SUFFICES ASSUME F PROVE G`, whose implicit proof is `BY ONLY` the
    -- step's own sequent, so there the step's name cites that sequent, with the domain
    -- formulas in scope. In the rest of the block the name cites `F`, which no other rule
    -- makes usable. Neither `H` nor the sequent is a fact there, and nothing reaches the
    -- enclosing block.
    let antecedentFormula ← lower antecedent
    let factFormula ← lower fact
    let conclusionFormula ← lower reduced
    let usable := scope.usable true [(.step name, fact, [])]
    let justification : ProfiledProof α :=
      .leaf (.byFacts true [.step name]) (usable.map (·.1))
    let tail ← resolveProfiled lower names ((name, fact) :: visible) scope rest
    return .namedHave name fact antecedentFormula factFormula conclusionFormula justification
      tail
  | _ => throw (.unsupportedStep names.unit)

/-- Resolve the proof of the theorem `name` under `profile`: `prepareLeafWith`, extended to a
structured proof of labelled assertion steps, named and unnamed `SUFFICES F` steps for a formula
`F`, named and unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` steps with ordinary assumptions, named
`CASE P` steps, named and unnamed
`HAVE F` steps, `USE` and `HIDE` steps and a `QED` leaf, nested to any depth. Projection, the
theorem's context, `NEW` domains, citations and the `ONLY` rule are those of `prepareLeafWith`; each
step's formula is lowered by the profile, and step names, `SUFFICES` assertions, `CASE` conditions
and branches and unnamed `HAVE` antecedents and formulas are scoped as in `prepare`
(`ProfiledProof`). A named `HAVE`, a named `SUFFICES F`, a named `SUFFICES ASSUME H₁, …, Hₖ PROVE
F` and an unnamed one with `k ≥ 2`, which `prepare` refuses, are scoped as tlapm reads them
(`ProfiledProof.namedHave`, `ProfiledProof.namedSufficesFormula`,
`ProfiledProof.namedSufficesSequent`, `ProfiledProof.sufficesComponents`). Another named
`SUFFICES`, an unnamed `CASE` and a `HAVE` on a goal not written `H => G` are refused by the
projection (`unsupportedSuffices`, `unsupportedCase`, `unsupportedHave`). Any other step is refused
(`unsupportedStep`). A leaf proof gives a single `ProfiledProof.leaf` with the status and usable
facts `prepareLeafWith` gives.

As for `prepareLeafWith`, the result is data: it certifies nothing, and a step it names is
not thereby established. -/
public def prepareProofWith {α : Type} (profile : LoweringProfile α) (source : String)
    (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except ProfileDiagnostic (ProfiledTheorem α) := do
  let (context, goal, proof) ← prepareTheoremWith profile source name maxDepth false
    fun lower names scope plan => resolveProfiled lower names [] scope plan
  return ⟨name, context, goal, proof⟩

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

private def Obligation.checkHypothesis (obligation : Obligation) (label : Surface.Ident) :
    Option (ExactCertificate obligation) := do
  let ⟨premise, inScope⟩ ← obligation.hypotheses.attach.find? (·.val.label == some label)
  let ⟨termEq⟩ ← matchTerm premise.proposition.term obligation.goal.term
  return .hypothesis premise inScope termEq

private def Obligation.checkFact (obligation : Obligation)
    (steps : List (CertifiedStep obligation)) :
    FactRef → Option (ExactCertificate obligation)
  | .assumption unit => do
    let ⟨premise, inScope⟩ ← obligation.assumptions.attach.find? (·.val.unit == unit)
    let ⟨termEq⟩ ← matchTerm premise.proposition.term obligation.goal.term
    return .assumption premise inScope termEq
  | .hypothesis label => obligation.checkHypothesis label
  | .sufficient unit => obligation.checkHypothesis (sufficesLabel unit)
  | .domain unit => obligation.checkHypothesis (newLabel unit)
  | .picked unit => obligation.checkHypothesis (pickLabel unit)
  | .antecedent unit => obligation.checkHypothesis (antecedentLabel unit)
  | .had unit => obligation.checkHypothesis (haveLabel unit)
  | .caseCondition unit => obligation.checkHypothesis (caseLabel unit)
  | .assumed unit => obligation.checkHypothesis (assumeLabel unit)
  | .component unit => obligation.checkHypothesis (componentLabel unit)
  | .branch _ | .theoremDecl _ | .instanceTheorem .. => none
  | .step name => do
    let some (_, ⟨goal, certificate⟩) := steps.find? (·.1 == name) | none
    let ⟨termEq⟩ ← matchTerm goal.term obligation.goal.term
    return .step goal certificate termEq

/-- The folded current goal, a bounded quantifier of kind `kind` over `S`, and
the folded membership `e \in T` have the same domain, with only the usable
definitions unfolded. -/
private def LeafViews.sameDomain (views : LeafViews) (kind : Surface.Quantifier) : Bool :=
  match views.goal, views.conclusion 0 with
  | some (.quant kind' _ (some domain) _), some (.mem false _ domain') =>
    sameQuantifier kind kind' && (matchTerm domain domain').isSome
  | _, _ => false

/-- Combine the certificates of a `WITNESS e \in S` step for the goal
`\E x \in S : P`: the membership must be `e \in S` with the goal's domain, and
the instance must be `P` with `e` for `x`. -/
private def Obligation.witnessCertificate (obligation : Obligation)
    (membership instantiated : Proposition) (shape : LeafViews)
    (domainCertificate : ExactCertificate (obligation.withGoal membership))
    (instanceCertificate : ExactCertificate (obligation.withGoal instantiated)) :
    Option (ExactCertificate obligation) :=
  match goalEq : obligation.goal.term, membershipEq : membership.term with
  | .quant .exists slot (some domain) body, .mem false element domain' => do
    unless shape.sameDomain .exists do none
    let ⟨sameDomain⟩ ← matchTerm domain' domain
    if instantiates : instantiatesAt slot element instantiated.term body = true then
      return .witness membership instantiated domainCertificate instanceCertificate slot element
        domain body goalEq (sameDomain ▸ membershipEq) instantiates
    else none
  | _, _ => none

/-- Combine the certificates of `SUFFICES ASSUME NEW x \in S PROVE P`. The
assertion must be `\A x \in S : P` and the domain formula `c \in S` for a
rigid declaration `c` that the assertion, the module assumptions and the
local hypotheses do not mention. The reduced goal must be `P` with `c` for `x`. -/
private def Obligation.sufficesCertificate (obligation : Obligation)
    (sufficient membership reduced : Proposition) (unit : Nat)
    (justification : ExactCertificate (obligation.withContext
      (obligation.hypotheses ++ [⟨some (sufficesLabel unit), sufficient⟩]) obligation.goal))
    (reducedCertificate : ExactCertificate (obligation.withContext
      (obligation.hypotheses ++ [⟨some (newLabel unit), membership⟩]) reduced)) :
    Option (ExactCertificate obligation) :=
  match sufficientEq : sufficient.term, membershipEq : membership.term with
  | .quant .forall slot (some domain) body, .mem false (.rigid eigen) domain' => do
    let ⟨sameDomain⟩ ← matchTerm domain' domain
    if instantiates : instantiatesAt slot (.rigid eigen) reduced.term body = true then
      if freshSufficient : freshIn eigen sufficient.term = true then
        if freshAssumptions :
            obligation.assumptions.all (freshIn eigen ·.proposition.term) = true then
          if freshHypotheses :
              obligation.hypotheses.all (freshIn eigen ·.proposition.term) = true then
            return .suffices sufficient membership reduced _ _ justification reducedCertificate
              eigen slot domain body sufficientEq (sameDomain ▸ membershipEq) instantiates
              freshSufficient (List.all_eq_true.mp freshAssumptions)
              (List.all_eq_true.mp freshHypotheses)
          else none
        else none
      else none
    else none
  | _, _ => none

/-- `TAKE x \in S` justifies the current goal by itself: its implicit `BY ONLY`
proof of the current goal from `SUFFICES ASSUME NEW x \in S PROVE P` is the
assertion itself, which here is the current goal. -/
private def Obligation.takeJustification (obligation : Obligation) (unit : Nat) :
    ExactCertificate (obligation.withContext
      (obligation.hypotheses ++ [⟨some (sufficesLabel unit), obligation.goal⟩]) obligation.goal) :=
  .hypothesis ⟨some (sufficesLabel unit), obligation.goal⟩
    (List.mem_append_right _ (List.mem_singleton_self _)) rfl

/-- Combine the certificates of `PICK x \in S : P` by existential elimination.
The justified formula must be `\E x \in S : P` and the domain formula
`c \in S` for a rigid declaration `c` that the existential, the goal, the
module assumptions and the local hypotheses do not mention. The instance must
be `P` with `c` for `x`, and `P` must be Boolean-valued. -/
private def Obligation.pickCertificate (obligation : Obligation)
    (existential membership instantiated : Proposition) (unit : Nat)
    (justification : ExactCertificate (obligation.withGoal existential))
    (restCertificate : ExactCertificate (obligation.withContext
      (obligation.hypotheses ++ [⟨some (newLabel unit), membership⟩,
        ⟨some (pickLabel unit), instantiated⟩]) obligation.goal)) :
    Option (ExactCertificate obligation) :=
  match existentialEq : existential.term, membershipEq : membership.term with
  | .quant .exists slot (some domain) body, .mem false (.rigid eigen) domain' => do
    let ⟨sameDomain⟩ ← matchTerm domain' domain
    if checks : instantiatesAt slot (.rigid eigen) instantiated.term body = true ∧
        booleanValued body = true ∧ freshIn eigen existential.term = true ∧
        freshIn eigen obligation.goal.term = true ∧
        obligation.assumptions.all (freshIn eigen ·.proposition.term) = true ∧
        obligation.hypotheses.all (freshIn eigen ·.proposition.term) = true then
      let ⟨instantiates, booleanBody, freshExistential, freshGoal, freshAssumptions,
        freshHypotheses⟩ := checks
      return .pick existential membership instantiated _ _ justification restCertificate
        eigen slot domain body existentialEq (sameDomain ▸ membershipEq) instantiates
        booleanBody freshExistential freshGoal (List.all_eq_true.mp freshAssumptions)
        (List.all_eq_true.mp freshHypotheses)
    else none
  | _, _ => none

/-- One more than every witness slot in the `instantiates` fragment of a term,
so no binder of the term uses it. -/
private def slotBound {signature : DataElab.ExternalSignature} : Term signature → Nat
  | .witness slot => slot + 1
  | .eq _ l r | .mem _ l r | .logic _ l r => max (slotBound l) (slotBound r)
  | .not x => slotBound x
  | .junction _ xs | .enum xs => xs.attach.foldl (fun bound ⟨x, _⟩ => max bound (slotBound x)) 0
  | .quant _ slot none body => max (slot + 1) (slotBound body)
  | .quant _ slot (some bound) body => max (slot + 1) (max (slotBound bound) (slotBound body))
  | _ => 0

/-- Combine the certificates of `HAVE F` on the goal `H => G`. The separately
lowered antecedent and reduced goal must be `H` and `G` up to binder slots, and
`H` must be Boolean-valued. -/
private def Obligation.haveCertificate (obligation : Obligation)
    (antecedent fact reduced : Proposition) (antecedentLabel factLabel : Option Surface.Ident)
    (justification : ExactCertificate (obligation.withContext
      (obligation.hypotheses ++ [⟨antecedentLabel, antecedent⟩]) fact))
    (restCertificate : ExactCertificate (obligation.withContext
      (obligation.hypotheses ++ [⟨factLabel, fact⟩]) reduced)) :
    Option (ExactCertificate obligation) :=
  match goalEq : obligation.goal.term with
  | .logic .implies left right =>
    let slot := max (slotBound left) (slotBound right)
    if checks : instantiatesAt slot (.enum []) antecedent.term left = true ∧
        instantiatesAt slot (.enum []) reduced.term right = true ∧
        booleanValued left = true then
      some (.have antecedent fact reduced _ _ justification restCertificate slot left right goalEq
        checks.1 checks.2.1 checks.2.2)
    else none
  | _ => none

/-- Recognize the complementary pairs of `Complementary`. -/
private def complementary {signature : DataElab.ExternalSignature} :
    (first second : Term signature) → Option (PLift (Complementary first second))
  | .eq negated left right, .eq negated' left' right' => do
    if flipped : negated' = !negated then
      let ⟨sameLeft⟩ ← matchTerm left' left
      let ⟨sameRight⟩ ← matchTerm right' right
      return ⟨by subst flipped sameLeft sameRight; exact .equality _ _ _⟩
    else none
  | .mem negated element set, .mem negated' element' set' => do
    if flipped : negated' = !negated then
      let ⟨sameElement⟩ ← matchTerm element' element
      let ⟨sameSet⟩ ← matchTerm set' set
      return ⟨by subst flipped sameElement sameSet; exact .membership _ _ _⟩
    else none
  | condition, .not negated => do
    if boolean : booleanValued condition = true then
      let ⟨same⟩ ← matchTerm negated condition
      return ⟨by subst same; exact .negation _ boolean⟩
    else none
  | .not negated, condition => do
    if boolean : booleanValued condition = true then
      let ⟨same⟩ ← matchTerm negated condition
      return ⟨by subst same; exact .symm (.negation _ boolean)⟩
    else none
  | _, _ => none

/-- A named `CASE` step whose proof is certified: the projected unit of its
condition, the condition and a certificate of the goal with the condition as a
further hypothesis. -/
private abbrev CertifiedBranch (obligation : Obligation) :=
  (unit : Nat) × (condition : Proposition) × ExactCertificate (obligation.withContext
    (obligation.hypotheses ++ [⟨some (caseLabel unit), condition⟩]) obligation.goal)

/-- Combine two certified `CASE` steps of the current block when they are the
only usable facts other than domain formulas and `PICK` bodies. Their
conditions must be complementary in the expanded terms and in the folded
views, so the usable definitions limit the comparison as at every leaf. -/
private def Obligation.caseCertificate (obligation : Obligation)
    (branches : List (CertifiedBranch obligation)) (facts : List FactRef) (views : LeafViews) :
    Option (ExactCertificate obligation) := do
  let [(.branch first, firstPosition), (.branch second, secondPosition)] :=
    facts.zipIdx.filter fun (fact, _) => !(fact matches .domain _ || fact matches .picked _)
    | none
  let ⟨_, firstCondition, firstCertificate⟩ ← branches.find? (·.1 == first)
  let ⟨_, secondCondition, secondCertificate⟩ ← branches.find? (·.1 == second)
  let (some firstView, some secondView) :=
    (views.conclusion firstPosition, views.conclusion secondPosition) | none
  unless (complementary firstView secondView).isSome do none
  let ⟨covered⟩ ← complementary firstCondition.term secondCondition.term
  return .caseSplit firstCondition secondCondition _ _ firstCertificate secondCertificate covered

/-- Certified steps remain citable with more local hypotheses. -/
private def liftSteps {obligation : Obligation} {hypotheses : List LocalHypothesis}
    {goal goal' : Proposition} (extra : List LocalHypothesis)
    (steps : List (CertifiedStep (obligation.withContext hypotheses goal))) :
    List (CertifiedStep (obligation.withContext (hypotheses ++ extra) goal')) :=
  steps.map fun (name, ⟨asserted, certificate⟩) =>
    (name, ⟨asserted, .weaken _ certificate rfl (List.subset_append_left _ _) rfl⟩)

/-- The sequent `ASSUME H PROVE F` of a `SUFFICES` step whose rest of the block is
certified: a certificate of `conclusion` (`F`) under the local hypotheses
`context` of the step followed by `premise` (`H`). `context` is contained in
`hypotheses`, the local hypotheses of a leaf in the step's proof. -/
private structure CertifiedSequent (obligation : Obligation) (hypotheses : List LocalHypothesis)
    where
  unit : Nat
  context : List LocalHypothesis
  premise : Proposition
  conclusion : Proposition
  certificate : ExactCertificate (obligation.withContext
    (context ++ [⟨some (assumeLabel unit), premise⟩]) conclusion)
  inScope : context ⊆ hypotheses

/-- Certified sequents remain usable with more local hypotheses. -/
private def liftSequents {obligation : Obligation} {hypotheses : List LocalHypothesis}
    (extra : List LocalHypothesis) (sequents : List (CertifiedSequent obligation hypotheses)) :
    List (CertifiedSequent obligation (hypotheses ++ extra)) :=
  sequents.map fun sequent =>
    { sequent with inScope := List.Subset.trans sequent.inScope (List.subset_append_left _ _) }

private theorem append_singleton_subset {α : Type u} {smaller larger : List α} (last : α)
    (fewer : smaller ⊆ larger) : smaller ++ [last] ⊆ larger ++ [last] :=
  List.append_subset.mpr ⟨List.Subset.trans fewer (List.subset_append_left _ _),
    List.subset_append_right _ _⟩

/-- Apply a usable `SUFFICES` sequent `ASSUME H PROVE F` at a leaf whose goal is
`F`: `H` must follow from one further usable fact, checked as a leaf with that
fact alone. The certificate cuts `H` with the certificate of the rest of the
step's block, weakened to the leaf's local hypotheses. The sequent is never a
hypothesis, so no leaf proves a formula from it alone. -/
private def Obligation.sequentCertificate (obligation : Obligation)
    (checkLeaf : (hypotheses : List LocalHypothesis) → (goal : Proposition) →
      List (CertifiedStep (obligation.withContext hypotheses goal)) → List FactRef →
      LeafViews → Option (ExactCertificate (obligation.withContext hypotheses goal)))
    (hypotheses : List LocalHypothesis) (goal : Proposition)
    (checked : List (CertifiedStep (obligation.withContext hypotheses goal)))
    (sequents : List (CertifiedSequent obligation hypotheses)) (facts : List FactRef)
    (views : LeafViews) : Option (ExactCertificate (obligation.withContext hypotheses goal)) :=
  facts.zipIdx.findSome? fun (fact, position) => do
    let .sufficient unit := fact | none
    let some sequent := sequents.find? (·.unit == unit) | none
    unless views.agree (views.conclusion position) views.goal do none
    let ⟨termEq⟩ ← matchTerm sequent.conclusion.term goal.term
    let premise := views.premise position 0
    let premiseCertificate ← facts.zipIdx.findSome? fun (other, cited) =>
      if cited != position && views.agree (views.conclusion cited) premise then
        checkLeaf hypotheses sequent.premise checked [other]
          ⟨views.signature, premise, (views.citations[cited]?).toList⟩
      else none
    let label := some (assumeLabel sequent.unit)
    return .cut sequent.premise label
      (.weaken _ sequent.certificate rfl (append_singleton_subset _ sequent.inScope) termEq)
      premiseCertificate

/-- Check a proof of `goal` under the local `hypotheses`, which are the
theorem's own followed by those of enclosing `SUFFICES` steps. `sequents` are
the usable `SUFFICES` sequents of enclosing steps whose proofs contain this
one. -/
private def Obligation.checkProof (obligation : Obligation)
    (checkLeaf : (hypotheses : List LocalHypothesis) → (goal : Proposition) →
      List (CertifiedStep (obligation.withContext hypotheses goal)) → List FactRef →
      LeafViews → Option (ExactCertificate (obligation.withContext hypotheses goal)))
    (hypotheses : List LocalHypothesis) (goal : Proposition)
    (checked : List (CertifiedStep (obligation.withContext hypotheses goal)))
    (branches : List (CertifiedBranch (obligation.withContext hypotheses goal)))
    (sequents : List (CertifiedSequent obligation hypotheses)) :
    FormulaProof → Option (ExactCertificate (obligation.withContext hypotheses goal))
  | .leaf (.byFacts ..) usable views | .leaf .obvious usable views =>
    ((obligation.withContext hypotheses goal).caseCertificate branches usable.facts views).orElse
      fun _ => (obligation.sequentCertificate checkLeaf hypotheses goal checked sequents
        usable.facts views).orElse fun _ => checkLeaf hypotheses goal checked usable.facts views
  | .leaf .. => none
  | .step name asserted proof rest => do
    let certificate ←
      obligation.checkProof checkLeaf hypotheses asserted checked [] sequents proof
    -- A child returns evidence for its assertion, and its local steps go out of scope.
    obligation.checkProof checkLeaf hypotheses goal
      ((name, ⟨asserted, certificate⟩) :: checked) branches sequents rest
  | .caseOf condition unit proof rest => do
    -- The step's proof proves the goal with the condition as a further
    -- hypothesis. The branch is not a formula step: only `caseCertificate`
    -- consumes it, in this block and for this goal.
    let assumed : LocalHypothesis := ⟨some (caseLabel unit), condition⟩
    let certificate ← obligation.checkProof checkLeaf (hypotheses ++ [assumed]) goal
      (liftSteps [assumed] checked) [] (liftSequents [assumed] sequents) proof
    obligation.checkProof checkLeaf hypotheses goal checked
      (⟨unit, condition, certificate⟩ :: branches) sequents rest
  | .witness membership domain shape instantiated rest => do
    let domainCertificate ←
      obligation.checkProof checkLeaf hypotheses membership checked [] sequents domain
    let instanceCertificate ←
      obligation.checkProof checkLeaf hypotheses instantiated checked [] sequents rest
    (obligation.withContext hypotheses goal).witnessCertificate membership instantiated shape
      domainCertificate instanceCertificate
  | .suffices sufficient justification membership reduced unit rest => do
    let assumed : LocalHypothesis := ⟨some (sufficesLabel unit), sufficient⟩
    let declared : LocalHypothesis := ⟨some (newLabel unit), membership⟩
    let justified ← obligation.checkProof checkLeaf (hypotheses ++ [assumed]) goal
      (liftSteps [assumed] checked) [] (liftSequents [assumed] sequents) justification
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [declared]) reduced
      (liftSteps [declared] checked) [] (liftSequents [declared] sequents) rest
    (obligation.withContext hypotheses goal).sufficesCertificate sufficient membership reduced
      unit justified proved
  | .take membership shape reduced unit rest => do
    -- Only the goal's own domain, compared in the folded views and in the
    -- expanded terms by `sufficesCertificate`.
    unless shape.sameDomain .forall do none
    let declared : LocalHypothesis := ⟨some (newLabel unit), membership⟩
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [declared]) reduced
      (liftSteps [declared] checked) [] (liftSequents [declared] sequents) rest
    let current := obligation.withContext hypotheses goal
    current.sufficesCertificate goal membership reduced unit (current.takeJustification unit)
      proved
  | .declare membership reduced unit rest => do
    -- A later `NEW` of a `SUFFICES` telescope: the goal is the previous declaration's reduced
    -- goal `\A xᵢ \in Sᵢ : …`, so the same rule as `TAKE` applies, with the goal as the assertion
    -- and its own implicit justification. The constant must be fresh for the goal and the
    -- hypotheses, which include the earlier domain formulas.
    let declared : LocalHypothesis := ⟨some (newLabel unit), membership⟩
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [declared]) reduced
      (liftSteps [declared] checked) [] (liftSequents [declared] sequents) rest
    let current := obligation.withContext hypotheses goal
    current.sufficesCertificate goal membership reduced unit (current.takeJustification unit)
      proved
  | .assume premise reduced unit rest => do
    -- An assumption `Hᵢ` of a `SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F`: the goal is
    -- `Hᵢ => G`, and the rest of the block proves `G` with `Hᵢ` as a further hypothesis. This is
    -- the `HAVE` rule with `Hᵢ` for both the antecedent and the fact, whose implicit proof is the
    -- hypothesis itself; `Hᵢ` must be Boolean-valued, as there.
    let assumed : LocalHypothesis := ⟨some (componentLabel unit), premise⟩
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [assumed]) reduced
      (liftSteps [assumed] checked) [] (liftSequents [assumed] sequents) rest
    (obligation.withContext hypotheses goal).haveCertificate premise premise reduced
      assumed.label assumed.label
      (.hypothesis assumed (List.mem_append_right _ (List.mem_singleton_self _)) rfl) proved
  | .pick existential justification membership instantiated unit rest => do
    -- The step's proof proves the existential in the current context. The rest
    -- of the block proves the unchanged goal with the domain formula and the
    -- body at the picked constant.
    let justified ←
      obligation.checkProof checkLeaf hypotheses existential checked [] sequents justification
    let declared : LocalHypothesis := ⟨some (newLabel unit), membership⟩
    let picked : LocalHypothesis := ⟨some (pickLabel unit), instantiated⟩
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [declared, picked]) goal
      (liftSteps [declared, picked] checked) [] (liftSequents [declared, picked] sequents) rest
    (obligation.withContext hypotheses goal).pickCertificate existential membership instantiated
      unit justified proved
  | .have antecedent fact justification reduced unit rest => do
    -- The implicit proof proves `F` from `H`. The rest of the block proves `G`
    -- from `F`. Neither is a hypothesis of the enclosing context. The implicit
    -- proof is `BY ONLY` the antecedent, so it uses no sequent.
    let assumed : LocalHypothesis := ⟨some (antecedentLabel unit), antecedent⟩
    let had : LocalHypothesis := ⟨some (haveLabel unit), fact⟩
    let justified ← obligation.checkProof checkLeaf (hypotheses ++ [assumed]) fact
      (liftSteps [assumed] checked) [] [] justification
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [had]) reduced
      (liftSteps [had] checked) [] (liftSequents [had] sequents) rest
    (obligation.withContext hypotheses goal).haveCertificate antecedent fact reduced
      (some (antecedentLabel unit)) (some (haveLabel unit)) justified proved
  | .sufficesFormula formula justification unit rest => do
    -- The step's proof proves the goal with `F` as a further hypothesis. The
    -- rest of the block proves `F` in the unchanged context, and `cut` discharges
    -- `F`, so it is not a hypothesis of the enclosing context.
    let assumed : LocalHypothesis := ⟨some (sufficesLabel unit), formula⟩
    let justified ← obligation.checkProof checkLeaf (hypotheses ++ [assumed]) goal
      (liftSteps [assumed] checked) [] (liftSequents [assumed] sequents) justification
    let proved ← obligation.checkProof checkLeaf hypotheses formula checked [] sequents rest
    return .cut formula (some (sufficesLabel unit)) justified proved
  | .sufficesSequent premise conclusion justification unit rest => do
    -- The rest of the block proves `F` with `H` as a further hypothesis. The
    -- step's proof proves the goal in the unchanged context, and a leaf there
    -- applies the sequent by cutting `H` with that certificate, so neither `H`
    -- nor the sequent is a hypothesis of the enclosing context.
    let assumed : LocalHypothesis := ⟨some (assumeLabel unit), premise⟩
    let proved ← obligation.checkProof checkLeaf (hypotheses ++ [assumed]) conclusion
      (liftSteps [assumed] checked) [] (liftSequents [assumed] sequents) rest
    let sequent : CertifiedSequent obligation hypotheses :=
      ⟨unit, hypotheses, premise, conclusion, proved, List.Subset.refl _⟩
    obligation.checkProof checkLeaf hypotheses goal checked [] (sequent :: sequents)
      justification

/-- The usable facts other than domain formulas of `NEW`, `TAKE` and `PICK`
declarations and bodies of `PICK` steps. Those are usable at the leaves in
their scope and come last, so the other facts keep their positions. The exact
checks consult them only when no other fact is usable. -/
private def otherFacts (facts : List FactRef) : List FactRef :=
  facts.filter fun fact => !(fact matches .domain _ || fact matches .picked _)

/-- A leaf whose only usable facts are domain formulas and `PICK` bodies
certifies from one of them whose folded view agrees with the goal. -/
private def Obligation.checkDomains (obligation : Obligation)
    (steps : List (CertifiedStep obligation)) (facts : List FactRef) (views : LeafViews) :
    Option (ExactCertificate obligation) :=
  facts.zipIdx.findSome? fun (fact, position) =>
    if views.agree (views.conclusion position) views.goal then obligation.checkFact steps fact
    else none

/-- Check leaves whose single usable fact is a module assumption, a local
hypothesis or an earlier certified step visible in the current proof block.
The usable facts are the leaf's citations and, except under `BY ONLY`, the
facts `USE` made usable. The fact must also match the goal with only the
usable definitions unfolded. A leaf without such facts can use one domain
formula of a `NEW`, `TAKE` or `PICK` declaration in scope, or one body of a
`PICK` step. A `SUFFICES` step combines the certificates of its proof and of
the rest of its block, and a `TAKE` step applies the same rule with the current
goal as the assertion. A `PICK` step combines the certificate of its proof of
the existential with that of the rest of its block by existential
elimination. A `HAVE F` step on the goal `H => G` combines the certificate of
its implicit proof of `F` from `H` with that of the rest of its block for `G`
from `F`. A leaf whose usable facts are two named `CASE` steps of its block,
with complementary conditions, combines the certificates of their proofs. A
`SUFFICES F` step cuts the certificate of its proof, which may use `F`, with
that of the rest of its block for `F`. In the proof of a
`SUFFICES ASSUME H PROVE F` step, a leaf for `F` with a further fact for `H`
cuts `H` with the certificate of the rest of the block for `F` from `H`. A
`SUFFICES ASSUME NEW x \in S, H₁, …, Hₖ PROVE F` step combines the `SUFFICES`
rule for `x` with one `HAVE` rule per `Hᵢ`, whose implicit proof is the
assumption itself, so a leaf of the rest of the block can use each `Hᵢ` as a
single usable fact. -/
public def Obligation.checkExact (obligation : Obligation) : Option (ExactCertificate obligation) :=
  obligation.checkProof (fun hypotheses goal steps facts views => match otherFacts facts with
    | [] => (obligation.withContext hypotheses goal).checkDomains steps facts views
    | [fact] =>
      if views.agree (views.conclusion 0) views.goal then
        (obligation.withContext hypotheses goal).checkFact steps fact
      else none
    | _ => none) obligation.hypotheses obligation.goal [] [] [] obligation.proof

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
A leaf with several usable facts can apply one certified rule whose premises
those facts cover. Every comparison must also hold between the leaf's folded
views, so a source definition is unfolded only when the leaf names it in `DEF`
or a `USE … DEF` in scope made it usable. -/
public def Context.checkExact (context : Context) :
    List ((obligation : Obligation) × Option (ExactCertificate obligation)) := Id.run do
  let mut checked : List (CheckedTheorem context) := []
  for statement in context.statements do
    let obligation := context.obligation statement
    let checkLeaf := fun hypotheses goal steps facts (views : LeafViews) => by
      let target := { statement with hypotheses, goal }
      change Option (ExactCertificate (context.obligation target))
      exact match otherFacts facts with
        | [.theoremDecl unit] =>
          if views.agree (views.conclusion 0) views.goal then do
            context.checkTheorem target (← findCertified checked unit)
          else none
        | [fact] =>
          if views.agree (views.conclusion 0) views.goal then
            (context.obligation target).checkFact steps fact
          else none
        | other@(_ :: _ :: _) => context.checkRule target checked steps other views
        | [] => (context.obligation target).checkDomains steps facts views
    let certificate :=
      obligation.checkProof checkLeaf obligation.hypotheses obligation.goal [] [] []
        obligation.proof
    checked := ⟨statement, certificate⟩ :: checked
  return checked.reverse.map fun ⟨statement, certificate⟩ =>
    ⟨context.obligation statement, certificate⟩

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd
