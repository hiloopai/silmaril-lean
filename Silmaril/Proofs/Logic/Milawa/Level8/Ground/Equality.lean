module

public import Silmaril.Logic.Milawa.Level8.Ground.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.Ground.Proofs

open Inference
open Level1 (Appeal)

abbrev Formed (ctx : Context) (term : Term) := termAtbl ctx term = true

abbrev Checked (ctx : Context) (f : Formula) :=
  { proof : Appeal // Level1.level.Accepts ctx proof f }

abbrev Equation (ctx : Context) (a b : Term) := Checked ctx (.pequal a b)

theorem Equation.formed {ctx : Context} {a b : Term} (eq : Equation ctx a b) :
    Formed ctx a ∧ Formed ctx b :=
  Bool.and_eq_true_iff.mp (wellFormed_of_accepts eq.property)

theorem formulaSyntax {ctx : Context} {f : Formula} (wf : f.wellFormed ctx.hasArity = true) :
    f.syntaxOk = true := by
  induction f with
  | pequal a b =>
    have h := Bool.and_eq_true_iff.mp wf
    exact Bool.and_eq_true_iff.mpr ⟨term_syntax_of_atbl (ctx := ctx) (term := a) h.1,
      term_syntax_of_atbl (ctx := ctx) (term := b) h.2⟩
  | pnot _ ih => exact ih wf
  | por _ _ ihL ihR =>
    have h := Bool.and_eq_true_iff.mp wf
    exact Bool.and_eq_true_iff.mpr ⟨ihL h.1, ihR h.2⟩

def reflexive {ctx : Context} (facts : ProofFacts ctx) {a : Term} (wf : Formed ctx a) :
    Equation ctx a a :=
  ⟨axiomInstance pequalReflexivity [("X", a)], by
    exact checked_axiomInstance facts.reflexivity (by rfl) [("X", a)]
      (by simp [substitutionOk, variableName, term_syntax_of_atbl wf]) (pequal_formed wf wf)⟩

def symmetric {ctx : Context} (facts : ProofFacts ctx) {a b : Term} (eq : Equation ctx a b) :
    Equation ctx b a :=
  ⟨commutePequal a b eq.val, commute_pequal eq.formed.1 eq.formed.2 facts.symmetry eq.property⟩

def transitive {ctx : Context} (facts : ProofFacts ctx) {a b c : Term}
    (first : Equation ctx a b) (second : Equation ctx b c) : Equation ctx a c :=
  ⟨transitivePequal none a b c first.val second.val,
    transitive_pequal (by simp) first.formed.1 first.formed.2 second.formed.2 facts.transitivity
      first.property second.property⟩

def resolve {ctx : Context} {a b : Formula} (negative : Bool)
    (fact : Checked ctx (if negative then .pnot a else a))
    (rule : Checked ctx (.por (if negative then a else .pnot a) b)) : Checked ctx b :=
  ⟨consume none a b negative fact.val rule.val, consume_checked none a b negative fact.property rule.property⟩

def beta {ctx : Context} {formals : List String} {body : Term} {args : Arguments}
    (left : Formed ctx (.lambda formals body args))
    (right : Formed ctx (body.substitute (formals.zip args.toList))) :
    Equation ctx (.lambda formals body args) (body.substitute (formals.zip args.toList)) :=
  ⟨node .betaReduction _, beta_reduction left right rfl⟩

@[simp] theorem toList_ofList (terms : List Term) : (Arguments.ofList terms).toList = terms := by
  induction terms with
  | nil => rfl
  | cons t ts ih => simp [Arguments.ofList, Arguments.toList, ih]

@[simp] private theorem ofList_toList (args : Arguments) : Arguments.ofList args.toList = args := by
  cases args with
  | nil => rfl
  | cons a as => simp [Arguments.toList, Arguments.ofList, ofList_toList as]
termination_by structural args

theorem length_substitute (args : Arguments) (sigma : Substitution) :
    (args.substitute sigma).length = args.length := by
  cases args with
  | nil => rfl
  | cons _ as => simp [Arguments.substitute, Arguments.length, length_substitute as sigma]
termination_by structural args

/-- The indices keep the left and right arguments aligned in source order. -/
inductive PairedArgs (ctx : Context) : Arguments → Arguments → Type where
  | nil : PairedArgs ctx .nil .nil
  | cons {a b : Term} {as bs : Arguments} (head : Equation ctx a b) (tail : PairedArgs ctx as bs) :
      PairedArgs ctx (.cons a as) (.cons b bs)

theorem PairedArgs.length_eq {ctx : Context} {as bs : Arguments} (pairs : PairedArgs ctx as bs) :
    as.length = bs.length := by
  induction pairs with
  | nil => rfl
  | cons _ _ ih => simp [Arguments.length, ih]

theorem PairedArgs.formed {ctx : Context} {as bs : Arguments} (pairs : PairedArgs ctx as bs) :
    as.wellFormed ctx.hasArity (fun _ => true) = true ∧
      bs.wellFormed ctx.hasArity (fun _ => true) = true := by
  induction pairs with
  | nil => exact ⟨rfl, rfl⟩
  | cons head _ ih =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨head.formed.1, ih.1⟩, Bool.and_eq_true_iff.mpr ⟨head.formed.2, ih.2⟩⟩

def PairedArgs.premises {ctx : Context} {as bs : Arguments} (goal : Formula) :
    PairedArgs ctx as bs → Formula
  | .nil => goal
  | .cons (a := a) (b := b) _ tail => .por (.pnot (.pequal a b)) (premises goal tail)

private theorem PairedArgs.premises_formed {ctx : Context} {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) {goal : Formula} (wf : goal.wellFormed ctx.hasArity = true) :
    (pairs.premises goal).wellFormed ctx.hasArity = true := by
  induction pairs with
  | nil => exact wf
  | cons head _ ih =>
    have formed := wellFormed_of_accepts head.property
    exact Bool.and_eq_true_iff.mpr ⟨formed, ih⟩

private theorem PairedArgs.functional_pattern {ctx : Context} {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) (name : String) (left right : List Term) :
    Level1.functionalEqualityOk left right (pairs.premises
      (.pequal (.call name (.ofList (left.reverse ++ as.toList)))
        (.call name (.ofList (right.reverse ++ bs.toList))))) = true := by
  induction pairs generalizing left right with
  | nil => simp [premises, Level1.functionalEqualityOk, Arguments.toList]
  | @cons a b _ _ _ _ ih =>
    simpa [premises, Arguments.toList, Level1.functionalEqualityOk, List.reverse_cons, List.append_assoc] using
      ih (a :: left) (b :: right)

private def PairedArgs.resolveAll {ctx : Context} {goal : Formula} {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) (implication : Checked ctx (pairs.premises goal)) : Checked ctx goal :=
  match pairs with
  | .nil => implication
  | .cons head tail => resolveAll tail (resolve false head implication)

def PairedArgs.named {ctx : Context} {name : String} {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) (left : Formed ctx (.call name as)) :
    Equation ctx (.call name as) (.call name bs) := by
  let goal := Formula.pequal (.call name as) (.call name bs)
  have right : Formed ctx (.call name bs) := by
    have h := (Bool.and_eq_true_iff.mp left).1
    rw [pairs.length_eq] at h
    exact Bool.and_eq_true_iff.mpr ⟨h, pairs.formed.2⟩
  have wf : (pairs.premises goal).wellFormed ctx.hasArity = true :=
    pairs.premises_formed (pequal_formed left right)
  have patternOk : Level1.functionalEqualityOk [] [] (pairs.premises goal) = true := by
    simpa [goal] using pairs.functional_pattern name [] []
  refine pairs.resolveAll ⟨node .functionalEquality (pairs.premises goal), ?_⟩
  apply Level1.accepts_iff.mpr
  simp [node, Appeal.claim, Appeal.checkTree, Appeal.checkForest, Level1.step, wf, formulaSyntax wf, patternOk]
  rfl

private structure Pair (ctx : Context) where
  lhs : Term
  rhs : Term
  proof : Equation ctx lhs rhs

private abbrev Bindings (ctx : Context) := List (String × Pair ctx)

private def Bindings.project {ctx : Context} (side : Pair ctx → Term)
    (bindings : Bindings ctx) : Substitution :=
  bindings.map fun (name, entry) => (name, side entry)

private theorem Bindings.lookup_project {ctx : Context} (side : Pair ctx → Term)
    (bindings : Bindings ctx) (name : String) :
    (bindings.project side).lookup name = (bindings.lookup name).map side := by
  induction bindings with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, pair⟩ := entry
    by_cases eq : name == key <;> simp [project, List.lookup, eq, ← ih]

private def PairedArgs.bind {ctx : Context} {as bs : Arguments} (pairs : PairedArgs ctx as bs)
    (formals : List String) : Bindings ctx :=
  match pairs, formals with
  | .cons (a := a) (b := b) head tail, x :: xs => (x, ⟨a, b, head⟩) :: tail.bind xs
  | _, _ => []

private theorem PairedArgs.project_left {ctx : Context} {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) (formals : List String) :
    (pairs.bind formals).project Pair.lhs = formals.zip as.toList := by
  induction pairs generalizing formals with
  | nil => simp [bind, Bindings.project, Arguments.toList]
  | cons _ _ ih =>
    cases formals <;> simp [bind, Bindings.project, Arguments.toList, ← ih]

private theorem PairedArgs.project_right {ctx : Context} {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) (formals : List String) :
    (pairs.bind formals).project Pair.rhs = formals.zip bs.toList := by
  induction pairs generalizing formals with
  | nil => simp [bind, Bindings.project, Arguments.toList]
  | cons _ _ ih =>
    cases formals <;> simp [bind, Bindings.project, Arguments.toList, ← ih]

private def lambdaJoin {ctx : Context} (facts : ProofFacts ctx) {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) {formals : List String} {body : Term}
    (left : Formed ctx (.lambda formals body as))
    (eq : Equation ctx (body.substitute ((pairs.bind formals).project Pair.lhs))
      (body.substitute ((pairs.bind formals).project Pair.rhs))) :
    Equation ctx (.lambda formals body as) (.lambda formals body bs) := by
  have right : Formed ctx (.lambda formals body bs) := by
    have wf := (Bool.and_eq_true_iff.mp left).1
    simp only [Bool.and_eq_true, beq_iff_eq] at wf
    exact Bool.and_eq_true_iff.mpr
      ⟨by simp [wf.1.1, ← pairs.length_eq, wf.1.2, wf.2], pairs.formed.2⟩
  rw [pairs.project_left, pairs.project_right] at eq
  exact transitive facts (transitive facts (beta left eq.formed.1) eq)
    (symmetric facts (beta right eq.formed.2))

mutual
  /-- Substitution of pairwise equal arguments. A nested lambda uses fresh
  bindings from its own actuals, then joins the two beta reductions. -/
  private def dualTerm {ctx : Context} (facts : ProofFacts ctx) (bindings : Bindings ctx)
      (term : Term) {scope : String → Bool} (wf : term.wellFormed ctx.hasArity scope = true) :
      Equation ctx (term.substitute (bindings.project Pair.lhs))
        (term.substitute (bindings.project Pair.rhs)) := by
    cases term with
    | var name =>
      simp only [Term.substitute, Bindings.lookup_project]
      cases h : bindings.lookup name with
      | none => exact reflexive facts (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp wf).1, rfl⟩)
      | some pair => exact pair.proof
    | quote value => exact reflexive facts (a := .quote value) rfl
    | call name args =>
      let pairs := dualArguments facts bindings args (Bool.and_eq_true_iff.mp wf).2
      have left : Formed ctx (.call name (args.substitute (bindings.project Pair.lhs))) := by
        have head := (Bool.and_eq_true_iff.mp wf).1
        exact Bool.and_eq_true_iff.mpr ⟨by simpa [length_substitute] using head, pairs.formed.1⟩
      exact pairs.named left
    | lambda formals body args =>
      have head := (Bool.and_eq_true_iff.mp wf).1
      let pairs := dualArguments facts bindings args (Bool.and_eq_true_iff.mp wf).2
      have left : Formed ctx (.lambda formals body (args.substitute (bindings.project Pair.lhs))) := by
        exact Bool.and_eq_true_iff.mpr ⟨by simpa [length_substitute] using head, pairs.formed.1⟩
      exact lambdaJoin facts pairs left
        (dualTerm facts (pairs.bind formals) body (Bool.and_eq_true_iff.mp head).2)
  termination_by structural term

  private def dualArguments {ctx : Context} (facts : ProofFacts ctx) (bindings : Bindings ctx)
      (args : Arguments) {scope : String → Bool} (wf : args.wellFormed ctx.hasArity scope = true) :
      PairedArgs ctx (args.substitute (bindings.project Pair.lhs))
        (args.substitute (bindings.project Pair.rhs)) :=
    match args with
    | .nil => .nil
    | .cons head tail =>
      .cons (dualTerm facts bindings head (Bool.and_eq_true_iff.mp wf).1)
        (dualArguments facts bindings tail (Bool.and_eq_true_iff.mp wf).2)
  termination_by structural args
end

def PairedArgs.lambda {ctx : Context} (facts : ProofFacts ctx) {as bs : Arguments}
    (pairs : PairedArgs ctx as bs) {formals : List String} {body : Term}
    (formed : Formed ctx (.lambda formals body as)) :
    Equation ctx (.lambda formals body as) (.lambda formals body bs) :=
  lambdaJoin facts pairs formed (dualTerm facts (pairs.bind formals) body
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).1).2)

end Silmaril.Milawa.Level8.Ground.Proofs
