module

public import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.Replacement
public import Silmaril.Logic.Milawa.Level11.Cleanup.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Fertilize.Proofs

open Level1 (Appeal)

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context} {p : ArityFormula ctx}

theorem obligations_iff : sourceObligationsOk ctx = true ↔ SourceObligations ctx := by
  simp only [sourceObligationsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.axioms, h.theorems⟩⟩

theorem environment_of_ok (ok : builderOk ctx = true) : Environment ctx := by
  simp only [builderOk, Bool.and_eq_true, obligations_iff] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

/-- A changed term implies the old clause under the common disjunct. -/
def literalImplication (env : Environment ctx) {x y : Term} (eq : TermEquality p x y)
    (whole : ArityClause ctx) (mem : x ∈ whole.terms) :
    Proof (¬ᶠ(lit eq.right) ∨ᶠ p ∨ᶠ whole.formula) :=
  let rule := substituteIntoNotEqual env eq.right Bridge.n eq.left
  let pivot := rotate (rotate rule)
  let moved := Proof.cut (Proof.commute
    (a := p) (b := eq.left =ᶠ eq.right) eq.checked) pivot
  let disjoined := Proof.insertNegNeg (rotate moved)
  unassociate (Proof.cut (rotate disjoined) (whole.memberImplies eq.left mem))

structure ClauseTransport (target replacement : ArityTerm ctx)
    (source whole : ArityClause ctx) where
  changed : ArityClause ctx
  exactTerms : changed.terms = source.terms.map (replaceTerm target.val replacement.val)
  implication : Proof (¬ᶠchanged.formula ∨ᶠ ¬ᶠ(target =ᶠ replacement) ∨ᶠ whole.formula)

def clauseTransport (env : Environment ctx) (target replacement : ArityTerm ctx)
    (whole source : ArityClause ctx) (sub : source.terms ⊆ whole.terms) :
    ClauseTransport target replacement source whole :=
  let mode := Mode.replace target replacement (Proof.schema (target =ᶠ replacement))
  match source with
  | .single term =>
    let eq := rewriteTerm env mode term.val term.property
    ⟨.single eq.right, rfl, literalImplication env eq whole (sub List.mem_cons_self)⟩
  | .cons term tail =>
    let eq := rewriteTerm env mode term.val term.property
    let head := literalImplication env eq whole (sub List.mem_cons_self)
    let rest := clauseTransport env target replacement whole tail
      (fun _ h => sub (List.mem_cons_of_mem _ h))
    ⟨.cons eq.right rest.changed, by simp [ArityClause.terms, rest.exactTerms, mode, TermEquality.right, Mode.right],
      Proof.mergeImplications head rest.implication⟩

def sourceHypothesis (env : Environment ctx) (target replacement : ArityTerm ctx)
    (original : ArityClause ctx)
    (member : negativeEquality target.val replacement.val ∈ original.terms ∨
      negativeEquality replacement.val target.val ∈ original.terms) :
    Proof ((target =ᶠ replacement) ∨ᶠ original.formula) :=
  if forward : negativeEquality target.val replacement.val ∈ original.terms then
    Proof.cut (hypothesis env target replacement)
      (original.memberImplies (notEqualTerm env target replacement) forward)
  else
    let selected := Proof.cut (hypothesis env replacement target)
      (original.memberImplies (notEqualTerm env replacement target)
        (member.resolve_left forward))
    Proof.commute (Proof.cut selected (equalityComm env replacement target))

structure Compiled (ctx : Context) (old : Goals) (children : List Appeal) where
  previous : GoalVector ctx old
  exactOutput : ∃ head, previous.proofs = head :: children.drop 1

theorem cons_formulas {first : Clause} {rest : Goals} {f : Formula}
    (claim : clauseFormula first = some f) :
    goalFormulas (first :: rest) = (goalFormulas rest).map (f :: ·) := by
  unfold goalFormulas
  rw [List.mapM_cons, claim]
  cases List.mapM clauseFormula rest <;> rfl

theorem shape_first {extras : Extras} {first : Clause} {rest current : Goals}
    (shape : shapeOk extras (first :: rest) current = true) :
    (negativeEquality extras.target extras.replacement ∈ first ∨
       negativeEquality extras.replacement extras.target ∈ first) ∧
    current = first.map (replaceTerm extras.target extras.replacement) :: rest := by
  simp only [shapeOk, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at shape
  exact ⟨shape.1.2, shape.2⟩

def compileValid (env : Environment ctx) (extras : Extras) (old current : Goals)
    (children : List Appeal) (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) : Compiled ctx old children := by
  have checks := Bool.and_eq_true_iff.mp source
  have oldOk := (Bool.and_eq_true_iff.mp checks.1).2
  have ⟨shape, arities⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks.1).1
  have ⟨targetOk, replacementOk⟩ := Bool.and_eq_true_iff.mp arities
  let target : ArityTerm ctx := ⟨extras.target, targetOk⟩
  let replacement : ArityTerm ctx := ⟨extras.replacement, replacementOk⟩
  cases old with
  | nil => cases shape
  | cons first rest =>
    obtain ⟨member, currentEq⟩ := shape_first shape
    cases first with
    | nil => simp at member
    | cons head tail =>
      have termsOk : (head :: tail).all (termAt ctx) = true := by
        simpa [goalsOk] using (Bool.and_eq_true_iff.mp oldOk).1
      let original := ArityClause.ofTerms head tail termsOk
      have origEq : original.terms = head :: tail := ArityClause.ofTerms_eq head tail termsOk
      let forward := clauseTransport env target replacement original original (fun _ h => h)
      have changed : forward.changed.terms = (head :: tail).map
          (replaceTerm extras.target extras.replacement) := by
        rw [forward.exactTerms, origEq]
      have oldClaim : clauseFormula (head :: tail) = some original.formula.val :=
        origEq ▸ original.formula_eq
      rw [currentEq, ← changed, cons_formulas forward.changed.formula_eq] at ordered
      cases children with
      | nil =>
        cases h : goalFormulas rest <;> simp [h] at ordered
      | cons firstChild remaining =>
        have ⟨headClaim, remainingClaims⟩ :
            firstChild.claim = forward.changed.formula.val ∧
              goalFormulas rest = some (remaining.map Appeal.claim) := by
          cases h : goalFormulas rest with
          | none => simp [h] at ordered
          | some fs =>
            have claims := List.cons.inj (Option.some.inj (show
              some (forward.changed.formula.val :: fs) =
                some (firstChild.claim :: remaining.map Appeal.claim) by simpa only [h, Option.map_some,
                  List.map_cons] using ordered))
            exact ⟨claims.1.symm, congrArg some claims.2⟩
        have checks := Bool.and_eq_true_iff.mp checked
        let firstProof : Proof forward.changed.formula := ⟨firstChild, headClaim, checks.1⟩
        let conditional := Proof.mp firstProof forward.implication
        let positive := sourceHypothesis env target replacement original (by simpa [origEq] using member)
        let result := Proof.contract (Proof.cut positive conditional)
        let tailProofs : GoalVector ctx rest := ⟨remaining, beq_iff_eq.mpr remainingClaims, checks.2⟩
        exact ⟨tailProofs.push oldClaim result, result.appeal, rfl⟩

def compileStepWith (ctx : Context) (env : Environment ctx) (extras : Extras)
    (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  if ok : sourceStepOk ctx extras old current && matchesGoals current children &&
      Appeal.checkForest ctx children then
    let checks := Bool.and_eq_true_iff.mp ok
    let guards := Bool.and_eq_true_iff.mp checks.1
    some (compileValid env extras old current children guards.1 (beq_iff_eq.mp guards.2)
      checks.2).previous.proofs
  else none

def compileStep (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  if ok : builderOk ctx then compileStepWith ctx (environment_of_ok ok) extras old current children
  else none

variable {extras : Extras} {old current : Goals} {children prior : List Appeal}
  {env : Environment ctx}

theorem compileStepWith_complete (env : Environment ctx)
    (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env extras old current children = some prior := by
  have matched : matchesGoals current children = true := beq_iff_eq.mpr ordered
  have ok := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨source, matched⟩, checked⟩
  unfold compileStepWith
  rw [dite_eq_left ok]
  exact ⟨_, rfl⟩

theorem compileStepWith_checked
    (compiled : compileStepWith ctx env extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ goalFormulas old = some (prior.map Appeal.claim) ∧
      Appeal.checkForest ctx prior = true ∧ (∃ first, prior = first :: children.drop 1) := by
  unfold compileStepWith at compiled
  split at compiled
  next ok =>
    have checks := Bool.and_eq_true_iff.mp ok
    have guards := Bool.and_eq_true_iff.mp checks.1
    let result := compileValid env extras old current children guards.1 (beq_iff_eq.mp guards.2) checks.2
    have output : result.previous.proofs = prior := Option.some.inj compiled
    rw [← output]
    exact ⟨guards.1, beq_iff_eq.mp result.previous.matchesGoals_eq,
      result.previous.checked, result.exactOutput⟩
  next => cases compiled

theorem compileStep_checked (compiled : compileStep ctx extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ builderOk ctx = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      ∃ first, prior = first :: children.drop 1 := by
  unfold compileStep at compiled
  split at compiled
  next builder =>
    obtain ⟨source, goals, checked, tail⟩ := compileStepWith_checked compiled
    exact ⟨source, builder, goals, checked, tail⟩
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
