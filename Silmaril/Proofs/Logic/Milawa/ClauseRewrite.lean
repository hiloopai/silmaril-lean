module

public import Silmaril.Logic.Milawa.ClauseRewrite.Defs
public import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.ClauseRewrite.Proofs

open Level1 (Appeal)
local notation "Accepts" => Level1.level.Accepts
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

private theorem root {ctx : Context} {p : Appeal} {f : Formula} (h : Accepts ctx p f) :
    p.claim = f := (Level1.accepts_iff.mp h).2

private theorem tree {ctx : Context} {p : Appeal} {f : Formula} (h : Accepts ctx p f) :
    p.checkTree ctx = true := (Level1.accepts_iff.mp h).1

private theorem wf {ctx : Context} {p : Appeal} {f : Formula} (h : Accepts ctx p f) :
    f.wellFormed ctx.hasArity = true :=
  Level1.derives_wellFormed (Level1.level_contract h)

private theorem syntactic_of {ctx : Context} {p : Appeal} {f : Formula} (h : Accepts ctx p f) :
    f.syntaxOk = true := by
  rw [← root h]
  have checked := tree h
  cases p with
  | node method claim children extras =>
    simp only [Appeal.checkTree, Bool.and_eq_true, Level1.step] at checked
    exact checked.1.1

private theorem schema_ok {ctx : Context} {a : Formula}
    (wellFormed : a.wellFormed ctx.hasArity = true) (syntactic : a.syntaxOk = true) :
    Accepts ctx (.node .propositionalSchema (∼a ⋎ a) [] .none) (∼a ⋎ a) := by
  have form : (∼a ⋎ a).syntaxOk = true := by
    simpa [Formula.syntaxOk, Formula.wellFormed] using syntactic
  exact Level1.accepts_iff.mpr ⟨by
    simp [Appeal.checkTree, Appeal.checkForest, Level1.step, form, wellFormed], rfl⟩

private theorem cut_ok {ctx : Context} {a b c : Formula} {p q : Appeal}
    (hp : Accepts ctx p (a ⋎ b)) (hq : Accepts ctx q (∼a ⋎ c)) :
    Accepts ctx (cut b c p q) (b ⋎ c) := by
  have sp := syntactic_of hp
  have sq := syntactic_of hq
  have form : (b ⋎ c).syntaxOk = true := by
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp sp).2,
      (Bool.and_eq_true_iff.mp sq).2⟩
  exact Level1.accepts_iff.mpr ⟨by
    simp [cut, Appeal.checkTree, Appeal.checkForest, Level1.step, form,
      root hp, root hq, tree hp, tree hq], rfl⟩

private theorem commute_ok {ctx : Context} {a b : Formula} {p : Appeal}
    (hp : Accepts ctx p (a ⋎ b)) : Accepts ctx (commute a b p) (b ⋎ a) := by
  apply cut_ok hp
  exact schema_ok (Bool.and_eq_true_iff.mp (wf hp)).1
    (Bool.and_eq_true_iff.mp (syntactic_of hp)).1

private theorem associateLeft_ok {ctx : Context} {a b c : Formula} {p : Appeal}
    (hp : Accepts ctx p (a ⋎ (b ⋎ c))) :
    Accepts ctx (associateLeft a b c p) ((a ⋎ b) ⋎ c) := by
  have syntactic := syntactic_of hp
  have form : ((a ⋎ b) ⋎ c).syntaxOk = true := by
    simpa [Formula.syntaxOk, Formula.wellFormed, Bool.and_assoc] using syntactic
  exact Level1.accepts_iff.mpr ⟨by
    simp [associateLeft, Appeal.checkTree, Appeal.checkForest, Level1.step, form,
      root hp, tree hp], rfl⟩

private theorem associateRight_ok {ctx : Context} {a b c : Formula} {p : Appeal}
    (hp : Accepts ctx p ((a ⋎ b) ⋎ c)) :
    Accepts ctx (associateRight a b c p) (a ⋎ (b ⋎ c)) :=
  commute_ok (associateLeft_ok (commute_ok (associateLeft_ok (commute_ok hp))))

private theorem expand_ok {ctx : Context} {a b : Formula} {p : Appeal}
    (wellFormed : a.wellFormed ctx.hasArity = true) (syntactic : a.syntaxOk = true)
    (hp : Accepts ctx p b) : Accepts ctx (expand a p) (a ⋎ b) := by
  have sp := syntactic_of hp
  have form : (a ⋎ b).syntaxOk = true := by
    exact Bool.and_eq_true_iff.mpr ⟨syntactic, sp⟩
  exact Level1.accepts_iff.mpr ⟨by
    simp [expand, Appeal.checkTree, Appeal.checkForest, Level1.step, root hp, tree hp,
      form, wellFormed], congrArg (Formula.por a) (root hp)⟩

private theorem contract_ok {ctx : Context} {a : Formula} {p : Appeal}
    (hp : Accepts ctx p (a ⋎ a)) : Accepts ctx (contract a p) a := by
  have syntactic := syntactic_of hp
  have form : a.syntaxOk = true := by
    simpa [Formula.syntaxOk, Formula.wellFormed] using syntactic
  exact Level1.accepts_iff.mpr ⟨by
    simp [contract, Appeal.checkTree, Appeal.checkForest, Level1.step, root hp, tree hp, form],
    rfl⟩

private theorem contractRight_ok {ctx : Context} {a p : Formula} {proof : Appeal}
    (hp : Accepts ctx proof (p ⋎ (a ⋎ a))) :
    Accepts ctx (contractRight p a proof) (p ⋎ a) := by
  have wellFormed : p.wellFormed ctx.hasArity = true :=
    ((Bool.and_eq_true_iff).mp (wf hp)).1
  have syntactic : p.syntaxOk = true :=
    ((Bool.and_eq_true_iff).mp (syntactic_of hp)).1
  exact contract_ok
    (associateLeft_ok (expand_ok wellFormed syntactic (commute_ok (associateLeft_ok hp))))

private theorem commuteRight_ok {ctx : Context} {a b p : Formula} {proof : Appeal}
    (hp : Accepts ctx proof (p ⋎ (a ⋎ b))) :
    Accepts ctx (commuteRight p a b proof) (p ⋎ (b ⋎ a)) := by
  have wa : a.wellFormed ctx.hasArity = true :=
    ((Bool.and_eq_true_iff).mp ((Bool.and_eq_true_iff).mp (wf hp)).2).1
  have wb : b.wellFormed ctx.hasArity = true :=
    ((Bool.and_eq_true_iff).mp ((Bool.and_eq_true_iff).mp (wf hp)).2).2
  have sa : a.syntaxOk = true :=
    ((Bool.and_eq_true_iff).mp ((Bool.and_eq_true_iff).mp (syntactic_of hp)).2).1
  have sb : b.syntaxOk = true :=
    ((Bool.and_eq_true_iff).mp ((Bool.and_eq_true_iff).mp (syntactic_of hp)).2).2
  unfold commuteRight
  apply contractRight_ok
  apply commute_ok
  apply associateLeft_ok
  apply associateLeft_ok
  apply expand_ok wb sb
  apply commute_ok
  apply associateLeft_ok
  apply associateLeft_ok
  apply commute_ok
  exact associateLeft_ok (expand_ok wa sa (associateLeft_ok hp))

private theorem betaImplication_ok {ctx : Context} {lhs rhs : Term}
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (beta : Accepts ctx (betaAppeal lhs rhs) (.pequal lhs rhs)) :
    Accepts ctx (betaImplication lhs rhs) (.pequal rhs (.quote .nil) ⋎ literal lhs) := by
  let nilTerm := Term.quote .nil
  let eqn := Formula.pequal lhs rhs
  let rhsNil := Formula.pequal rhs nilTerm
  let lhsLit := literal lhs
  let sigma : Substitution := [("X", rhs), ("Y", nilTerm), ("Z", lhs)]
  let schema := Appeal.node .theorem substituteIntoNotPequal [] .none
  have schemaOk : schema.checkTree ctx = true := by
    have wellFormed : substituteIntoNotPequal.wellFormed ctx.hasArity = true := rfl
    have syntactic : substituteIntoNotPequal.syntaxOk = true := rfl
    simp [schema, Level1.step, Appeal.checkTree, Appeal.checkForest, wellFormed, syntactic, fact]
  have w := Bool.and_eq_true_iff.mp (wf beta)
  have s := Bool.and_eq_true_iff.mp (syntactic_of beta)
  have subOk : substitutionOk sigma = true := by
    simp [substitutionOk, sigma, nilTerm, variableName, Term.syntaxOk, Term.wellFormed, s.1, s.2]
  have formulaEq : substituteIntoNotPequal.substitute sigma =
      (rhsNil ⋎ (∼eqn ⋎ lhsLit)) := rfl
  have instanceSyntax : (rhsNil ⋎ (∼eqn ⋎ lhsLit)).syntaxOk = true := by
    simp [Formula.syntaxOk, Formula.wellFormed, nilTerm, eqn, rhsNil, lhsLit, literal,
      Term.wellFormed, s.1, s.2]
  have instanceWf : (rhsNil ⋎ (∼eqn ⋎ lhsLit)).wellFormed ctx.hasArity = true := by
    simp [Formula.wellFormed, nilTerm, eqn, rhsNil, lhsLit, literal, Term.wellFormed, w.1, w.2]
  have instanceOk : Accepts ctx
      (.node .instantiation (substituteIntoNotPequal.substitute sigma) [schema] (.substitution sigma))
      (rhsNil ⋎ (∼eqn ⋎ lhsLit)) := Level1.accepts_iff.mpr ⟨by
    change (Level1.step ctx .instantiation (substituteIntoNotPequal.substitute sigma)
      [substituteIntoNotPequal] (.substitution sigma) && (schema.checkTree ctx && true)) = true
    simp [Level1.step, schemaOk, formulaEq, instanceSyntax, instanceWf, subOk], formulaEq⟩
  have groupWf : (lhsLit ⋎ rhsNil).wellFormed ctx.hasArity = true := by
    simp [Formula.wellFormed, lhsLit, rhsNil, literal, nilTerm, Term.wellFormed, w.1, w.2]
  have groupSyntax : (lhsLit ⋎ rhsNil).syntaxOk = true := by
    simp [Formula.syntaxOk, Formula.wellFormed, lhsLit, rhsNil, literal, nilTerm,
      Term.wellFormed, s.1, s.2]
  unfold betaImplication
  exact commute_ok (contract_ok (cut_ok (commute_ok (expand_ok groupWf groupSyntax beta))
    (associateRight_ok (commute_ok instanceOk))))

private theorem undoBeta_ok {ctx : Context} {lhs rhs : Term} {suffix : Option Formula}
    {proof : Appeal} (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (evidence : lhs ≠ rhs → Accepts ctx (betaAppeal lhs rhs) (.pequal lhs rhs))
    (hp : Accepts ctx proof (appendDisjunct (literal rhs) suffix)) :
    Accepts ctx (undoBeta lhs rhs suffix proof) (appendDisjunct (literal lhs) suffix) := by
  by_cases same : lhs = rhs
  · subst lhs
    simpa [undoBeta] using hp
  · have beta := evidence same
    have implication := betaImplication_ok fact beta
    cases suffix with
    | none =>
      have w := (Bool.and_eq_true_iff.mp (wf beta)).1
      have s := (Bool.and_eq_true_iff.mp (syntactic_of beta)).1
      have litWf : (literal lhs).wellFormed ctx.hasArity = true := by
        simp [literal, Formula.wellFormed, Term.wellFormed, w]
      have litSyntax : (literal lhs).syntaxOk = true := by
        simp [literal, Formula.syntaxOk, Formula.wellFormed, Term.wellFormed, s]
      simpa [undoBeta, same, appendDisjunct, literal] using
        contract_ok (cut_ok implication (commute_ok (expand_ok litWf litSyntax hp)))
    | some tail =>
      simpa [undoBeta, same, appendDisjunct, literal] using cut_ok implication hp

theorem rewind_ok {ctx : Context} {lhs rhs : Term} {box : Hypbox} {proof : Appeal}
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (evidence : lhs ≠ rhs → Accepts ctx (betaAppeal lhs rhs) (.pequal lhs rhs))
    (hp : Accepts ctx proof (resultGoal rhs box)) :
    Accepts ctx (rewind lhs rhs box proof) (originalGoal lhs box) := by
  rcases box with ⟨left, right⟩
  cases left <;> cases right <;>
    simp only [rewind, clause, originalGoal, resultGoal, List.map, Level1.disjoin,
      prependDisjunct, appendDisjunct, Option.elim] at hp ⊢
  · exact undoBeta_ok (suffix := none) fact evidence hp
  · exact undoBeta_ok (suffix := some _) fact evidence hp
  · exact undoBeta_ok (suffix := some _) fact evidence (commute_ok hp)
  · exact associateLeft_ok (undoBeta_ok (suffix := some _) fact evidence
      (commute_ok (associateLeft_ok (commuteRight_ok hp))))

theorem advance_ok {ctx : Context} {term : Term} {box : Hypbox} {proof : Appeal}
    (hp : Accepts ctx proof (originalGoal term box)) :
    Accepts ctx (advance term box proof) (resultGoal term box) := by
  rcases box with ⟨left, right⟩
  cases left <;> cases right <;>
    simp only [advance, clause, originalGoal, resultGoal, List.map, Level1.disjoin,
      prependDisjunct, appendDisjunct, Option.elim] at hp ⊢
  · exact hp
  · exact hp
  · exact commute_ok hp
  · exact commuteRight_ok (associateRight_ok (commute_ok (associateRight_ok hp)))

theorem stateGoal_start (todo : List Term) : stateGoal todo [] = clause todo := by
  cases todo <;> rfl

theorem stateGoal_next (rhs : Term) (todo done : List Term) :
    stateGoal todo (rhs :: done) = some (resultGoal rhs ⟨todo, done⟩) := by
  cases todo <;> rfl

theorem rewindSteps_ok {ctx : Context} {steps : List Transition} {initial goal : Formula}
    {proof : Appeal} (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (chain : RewindChain ctx (some initial) steps (some goal))
    (accepted : Accepts ctx proof initial) :
    ∃ witness, rewindSteps proof steps = some witness ∧ Accepts ctx witness goal := by
  generalize hFrom : some initial = start at chain
  generalize hGoal : some goal = finish at chain
  induction chain generalizing initial goal proof with
  | nil state =>
    have eq := Option.some.inj (hFrom.trans hGoal.symm)
    subst goal
    exact ⟨proof, rfl, accepted⟩
  | @cons next target step rest position evidence chain ih =>
    have exactResult := Option.some.inj (hFrom.trans position)
    subst initial
    obtain ⟨witness, lowered, checked⟩ :=
      ih (rewind_ok fact evidence accepted) rfl hGoal
    exact ⟨witness, by simp [rewindSteps, root accepted, lowered], checked⟩

theorem variableBeta_ok {ctx : Context} {enabled : Bool} {lhs rhs : Term}
    (wellFormed : termAtbl ctx lhs = true) (reduced : variableBeta enabled lhs = some rhs)
    (changed : lhs ≠ rhs) : Accepts ctx (betaAppeal lhs rhs) (.pequal lhs rhs) := by
  unfold variableBeta at reduced
  split at reduced
  next name =>
    exact False.elim (changed (Option.some.inj reduced))
  next formal body actual =>
    by_cases same : formal = body
    · subst body
      cases enabled
      · exact False.elim (changed (by simpa using reduced))
      · have eq : Term.var actual = rhs := by simpa using reduced
        subst rhs
        have names : variableName formal = true ∧ variableName actual = true := by
          simpa [termAtbl, Term.wellFormed, Arguments.wellFormed, Arguments.length] using wellFormed
        exact Level1.accepts_iff.mpr ⟨by
          simp [betaAppeal, Appeal.checkTree, Appeal.checkForest, Level1.step, Formula.syntaxOk,
            Formula.wellFormed, Term.wellFormed, Arguments.wellFormed, Arguments.length,
            Arguments.toList, Term.substitute, names.1, names.2], rfl⟩
    · simp [same] at reduced
  next => contradiction

theorem checkWitness_iff {ctx : Context} {goal : Formula} {children : List Appeal}
    {candidate witness : Appeal} :
    checkWitness ctx goal children candidate = some witness ↔
      candidate = witness ∧ Appeal.checkForest ctx children = true ∧ Accepts ctx witness goal := by
  rw [Level1.accepts_iff]
  by_cases condition :
      Appeal.checkForest ctx children = true ∧ candidate.claim = goal ∧
        candidate.checkTree ctx = true
  · obtain ⟨childrenOk, claimOk, treeOk⟩ := condition
    simp [checkWitness, childrenOk, claimOk, treeOk]
    intro eq
    subst witness
    simp [claimOk, treeOk]
  · constructor
    · intro accepted
      simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at accepted
      simp at accepted
      exact False.elim (condition ⟨accepted.1.1.1, accepted.1.1.2, accepted.1.2⟩)
    · rintro ⟨rfl, childrenOk, treeOk, claimOk⟩
      exact False.elim (condition ⟨childrenOk, claimOk, treeOk⟩)

theorem checkedResult_iff {ctx : Context} {goal f : Formula} {children : List Appeal}
    {candidate : Option Appeal} :
    ((candidate >>= checkWitness ctx goal children).map Appeal.claim = some f) ↔
      f = goal ∧ Appeal.checkForest ctx children = true ∧
      ∃ witness, candidate = some witness ∧ Accepts ctx witness f := by
  constructor
  · intro checked
    cases h : candidate with
    | none => simp [h] at checked
    | some proof =>
      cases hw : checkWitness ctx goal children proof with
      | none => simp [h, hw] at checked
      | some witness =>
        have fClaim : witness.claim = f := by simpa [h, hw] using checked
        obtain ⟨rfl, childrenOk, witnessOk⟩ := checkWitness_iff.mp hw
        have rootEq := fClaim.symm.trans (root witnessOk)
        exact ⟨rootEq, childrenOk, proof, rfl, by rwa [rootEq]⟩
  · rintro ⟨rfl, childrenOk, witness, rfl, accepted⟩
    have hw := checkWitness_iff.mpr ⟨rfl, childrenOk, accepted⟩
    simp [hw, root accepted]

end Silmaril.Milawa.ClauseRewrite.Proofs
