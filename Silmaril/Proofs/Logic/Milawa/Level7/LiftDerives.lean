module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
import Silmaril.Logic.Milawa.ClauseRules.Thms
import Silmaril.Logic.Milawa.Builders.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality

public section

namespace Silmaril.Milawa.ClauseRules.Level7.Proofs

open Builders Builders.Proofs Level1

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por

variable {ctx : Context}

private abbrev falseLiteral := literal nilTerm

private def assignmentGuard (assignment : Assignment) : Formula :=
  ((assignmentDisjunction assignment).map Disjunction.formula).getD falseLiteral

mutual
  private theorem factorEmpty (term : Term) : factor [] term = term := by
    cases term with
    | var | quote => rfl
    | lambda _ _ args => simp only [factor, factorEmptyArgs args]
    | call name args =>
      rw [factor, factorEmptyArgs]
      unfold factorCall
      split <;> rfl

  private theorem factorEmptyArgs (args : Arguments) : factorArgs [] args = args := by
    cases args with
    | nil => rfl
    | cons head tail => simp only [factorArgs, factorEmpty head, factorEmptyArgs tail]
end

private theorem swapLeading {a b c : Formula} (d : Derives ctx (a ⋎ b ⋎ c)) :
    Derives ctx (b ⋎ a ⋎ c) :=
  Disjunction.deriveOfSameLeaves (.join (.leaf a) (.join (.leaf b) (.leaf c)))
    (.join (.leaf b) (.join (.leaf a) (.leaf c))) d (by
      simp [Disjunction.leaves, or_left_comm])

private theorem withBinding (assignment : Assignment) (entry : Term × Bool) {f : Formula}
    (d : Derives ctx (assignmentGuard (entry :: assignment) ⋎ f)) :
    Derives ctx (assignmentGuard assignment ⋎ bindingNegation entry ⋎ f) := by
  cases assignment with
  | nil => exact expand rfl d
  | cons head rest => exact swapLeading (associateRight d)

private theorem resolveTest {p f : Formula} {test : Term}
    (yes : Derives ctx (p ⋎ (test ≐ nilTerm) ⋎ f))
    (no : Derives ctx (p ⋎ literal test ⋎ f)) : Derives ctx (p ⋎ f) :=
  contract (cut (swapLeading yes) (swapLeading no))

private theorem combineBranches (basis : FactorBasis ctx) (normal : NormalArities ctx)
    {p : Formula} {term test yes no : Term} (testOk : TermOK ctx test)
    (dy : Derives ctx (p ⋎ (test ≐ nilTerm) ⋎ (term ≐ yes)))
    (dn : Derives ctx (p ⋎ literal test ⋎ (term ≐ no))) :
    Derives ctx (p ⋎ (term ≐ if yes = no then yes else ifTerm test yes no)) := by
  split
  next eq =>
    subst no
    exact resolveTest dy dn
  next =>
    have yesOk := (wfEq (wfOr (wfOr (derives_wellFormed dy)).2).2).2
    have noOk := (wfEq (wfOr (wfOr (derives_wellFormed dn)).2).2).2
    have pOk := (wfOr (derives_wellFormed dy)).1
    have ifY := ifNotNilInstance basis.ifNotNil normal.ifArity testOk yesOk noOk
    have ifN := ifNilInstance basis.ifNil normal.ifArity testOk yesOk noOk
    have eqBasis := basis.toEqualityBasis
    have toYes := contextualSymmetry eqBasis (associate (expand pOk ifY))
    have toNo := contextualSymmetry eqBasis (associate (expand pOk ifN))
    exact resolveTest
      (associateRight (contextualTransitivity eqBasis (associate dy) toYes))
      (associateRight (contextualTransitivity eqBasis (associate dn) toNo))

private theorem factorUnder (basis : FactorBasis ctx) (normal : NormalArities ctx)
    (term : Term) (wf : TermOK ctx term) (assignment : Assignment)
    (keys : ∀ e ∈ assignment, TermOK ctx e.1) :
    Derives ctx (assignmentGuard assignment ⋎ (term ≐ factor assignment term)) := by
  cases assignment with
  | nil =>
    rw [factorEmpty]
    exact expand rfl (reflexivity basis.toEqualityBasis wf)
  | cons head rest =>
    apply factorCheck_derives basis normal (method := "CLAUSE.FACTOR-BLDR")
      (children := []) (extras := some ⟨term, head :: rest⟩)
    exact factorCheck_iff.2 ⟨rfl, rfl, ⟨_, rfl, wf, keys, rfl⟩⟩

private theorem caseSplitUnder (basis : FactorBasis ctx) (normal : NormalArities ctx)
    (term : Term) (wf : TermOK ctx term) (tests : List Term)
    (testWf : ∀ t ∈ tests, TermOK ctx t) (assignment : Assignment)
    (keys : ∀ e ∈ assignment, TermOK ctx e.1) :
    Derives ctx (assignmentGuard assignment ⋎ (term ≐ caseSplit term tests assignment)) := by
  induction tests generalizing assignment with
  | nil => exact factorUnder basis normal term wf assignment keys
  | cons test rest ih =>
    have testOk := testWf test List.mem_cons_self
    have tailOk : ∀ t ∈ rest, TermOK ctx t := fun t h => testWf t (List.mem_cons_of_mem _ h)
    have keyOk (v : Bool) : ∀ e ∈ (test, v) :: assignment, TermOK ctx e.1 := by
      intro e h
      rcases List.mem_cons.1 h with rfl | hm
      · exact testOk
      · exact keys e hm
    exact combineBranches basis normal testOk
      (withBinding assignment (test, true) (ih tailOk _ (keyOk true)))
      (withBinding assignment (test, false) (ih tailOk _ (keyOk false)))

private theorem unguard {f : Formula} (basis : FactorBasis ctx)
    (d : Derives ctx (falseLiteral ⋎ f)) : Derives ctx f :=
  contract (cut (rightExpand (reflexivity basis.toEqualityBasis (a := nilTerm) rfl)
    (wfOr (derives_wellFormed d)).2) d)

private theorem caseSplitDerives (basis : FactorBasis ctx) (normal : NormalArities ctx)
    {term : Term} (wf : TermOK ctx term) {tests : List Term}
    (keys : ∀ t ∈ tests, TermOK ctx t) :
    Derives ctx (term ≐ caseSplit term tests []) :=
  unguard basis (caseSplitUnder basis normal term wf tests keys [] (by simp))

mutual
  private theorem simpleTestsWf (term : Term) (wf : TermOK ctx term) :
      ∀ test ∈ simpleTests term, TermOK ctx test := by
    cases term with
    | var | quote => simp [simpleTests]
    | lambda _ _ actuals =>
      exact simpleTestsArgsWf actuals (Bool.and_eq_true_iff.mp wf).2
    | call name args =>
      have argsWf := (Bool.and_eq_true_iff.mp wf).2
      have recurse := simpleTestsArgsWf args argsWf
      intro test member
      unfold simpleTests at member
      split at member
      next _ a b c eq =>
        obtain ⟨rfl, rfl⟩ := Term.call.inj eq
        split at member
        · rcases List.mem_cons.1 member with rfl | tail
          · exact (Bool.and_eq_true_iff.mp argsWf).1
          · exact recurse test (by
              simp only [simpleTestsArgs, List.append_nil, List.mem_append] at *
              exact .inr tail)
        · exact recurse test (by simpa [simpleTestsArgs, List.append_assoc] using member)
      next _ _ _ _ eq =>
        obtain ⟨rfl, rfl⟩ := Term.call.inj eq
        exact recurse test member
      next _ _ _ _ eq => contradiction
      next => simp at member

  private theorem simpleTestsArgsWf (args : Arguments)
      (wf : args.wellFormed ctx.hasArity (fun _ => true) = true) :
      ∀ test ∈ simpleTestsArgs args, TermOK ctx test := by
    cases args with
    | nil => simp [simpleTestsArgs]
    | cons head tail =>
      obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp wf
      intro test member
      exact (List.mem_append.1 member).elim (simpleTestsWf head ha test)
        (simpleTestsArgsWf tail ht test)
end

private theorem ifCongruence (basis : FactorBasis ctx) (normal : NormalArities ctx)
    {a b c x y z : Term} (ha : Derives ctx (a ≐ x)) (hb : Derives ctx (b ≐ y))
    (hc : Derives ctx (c ≐ z)) : Derives ctx (ifTerm a b c ≐ ifTerm x y z) :=
  unguard basis (congrCall "IF" rfl normal.ifArity
    (.cons (expand rfl ha) (.cons (expand rfl hb) (.cons (expand rfl hc) .nil))) rfl)

private theorem liftStepDerives (basis : FactorBasis ctx) (normal : NormalArities ctx)
    (budget : Option Nat) (term : Term) (wf : TermOK ctx term) :
    Derives ctx (term ≐ (liftStep budget term).1) := by
  fun_induction liftStep budget term with
  | case1 budget a b c na aa ea nb ab eb nc ac ec iha ihb ihc =>
    have parts := (Bool.and_eq_true_iff.mp wf).2
    have wa := (Bool.and_eq_true_iff.mp parts).1
    have wb := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parts).2).1
    have wc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp parts).2).2).1
    have ha := iha wa
    have hb := ihb wb
    have hc := ihc wc
    rw [ea] at ha
    rw [eb] at hb
    rw [ec] at hc
    exact ifCongruence basis normal ha hb hc
  | case2 => exact reflexivity basis.toEqualityBasis wf
  | case3 budget term noIf notSimple =>
    apply caseSplitDerives basis normal wf
    intro test member
    apply simpleTestsWf _ wf test
    cases budget with
    | none => exact member
    | some k => exact List.mem_of_mem_take member

private theorem appendEquality (basis : FactorBasis ctx) {a b c : Term}
    (ab : Derives ctx (a ≐ b)) (bc : Derives ctx (b ≐ c)) : Derives ctx (a ≐ c) :=
  unguard basis (contextualTransitivity basis.toEqualityBasis (expand rfl ab) (expand rfl bc))

theorem liftTermDerives (basis : FactorBasis ctx) (normal : NormalArities ctx)
    (budget : Option Nat) (term : Term) (wf : TermOK ctx term) :
    Derives ctx (term ≐ liftTerm budget term) := by
  cases budget with
  | none =>
    change Derives ctx (term ≐ liftUnlimited term)
    fun_induction liftUnlimited term
    · exact reflexivity basis.toEqualityBasis wf
    · have d := liftStepDerives basis normal none _ wf
      exact appendEquality basis d (by apply_assumption; exact (wfEq (derives_wellFormed d)).2)
  | some budget =>
    change Derives ctx (term ≐ liftLimited budget term)
    fun_induction liftLimited budget term
    · exact reflexivity basis.toEqualityBasis wf
    · exact reflexivity basis.toEqualityBasis wf
    · rename_i budget term _ _ next ih
      have d := liftStepDerives basis normal (some budget) term wf
      exact appendEquality basis d (ih (wfEq (derives_wellFormed d)).2)

end Silmaril.Milawa.ClauseRules.Level7.Proofs
