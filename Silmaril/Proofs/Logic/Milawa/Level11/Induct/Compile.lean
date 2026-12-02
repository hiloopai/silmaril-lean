module

public import Silmaril.Proofs.Logic.Milawa.Level11.Induct.Formula

@[expose] public section

namespace Silmaril.Milawa.Level11.Induct.Proofs

open Level1

def sourceEnvironment {ctx : Context} (ifArity : ctx.hasArity "IF" 3 = true)
    (equalArity : ctx.hasArity "EQUAL" 2 = true)
    (obligations : SourceObligations ctx) : FormulaEnvironment ctx :=
  let trans := theoremProof (a := SourceTheorems.equalityTrans (.var "X") (.var "Y") (.var "Z"))
    rfl (obligations.theorems _ (by simp [sourceTheorems]))
  let notNil := theoremProof (a := SourceTheorems.notTruthOrNotNil (.var "X"))
    rfl (obligations.theorems _ (by simp [sourceTheorems]))
  ⟨ifArity, equalArity, obligations.axioms, trans.appeal, trans.valid, notNil.appeal, notNil.valid⟩

def formulaEnvironment {ctx : Context} (ok : builderOk ctx = true) :
    FormulaEnvironment ctx := by
  simp only [builderOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have axioms := ok.2
  have refl := axioms (FormulaAxioms.reflexivity (.var "X")) (by simp [formulaAxioms, sourceAxioms])
  have eq := axioms (FormulaAxioms.equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2"))
    (by simp [formulaAxioms])
  have tNotNil := axioms FormulaAxioms.truthNotNil (by simp [formulaAxioms])
  let trans := deriveEqualityTrans refl eq (x := .var "X") (y := .var "Y") (z := .var "Z") rfl rfl rfl
  let notNil := deriveNotTruthOrNotNil refl eq tNotNil (x := .var "X") rfl
  exact ⟨ok.1.1.1.1, ok.1.1.1.2, fun f mem => axioms f (List.mem_append_left _ mem),
    trans.appeal, trans.valid, notNil.appeal, notNil.valid⟩

structure LoweredPrefix (ctx : Context) (fs rest : List Formula) (children : List Appeal) where
  appeals : List Appeal
  claims : appeals.map Appeal.claim = fs
  checked : Appeal.checkForest ctx appeals = true
  tailClaims : (children.drop fs.length).map Appeal.claim = rest
  tailChecked : Appeal.checkForest ctx (children.drop fs.length) = true

def lowerPrefix {ctx : Context} (env : FormulaEnvironment ctx)
    (fs : List Formula) (children : List Appeal) {rest : List Formula}
    (ordered : children.map Appeal.claim = fs.map (literal ∘ formulaTerm) ++ rest)
    (checked : Appeal.checkForest ctx children = true) : LoweredPrefix ctx fs rest children :=
  match fs, children with
  | [], children => ⟨[], rfl, rfl, ordered, checked⟩
  | _ :: _, [] => False.elim (by cases ordered)
  | f :: fs, child :: children =>
      have claims := List.cons.inj ordered
      have checks := Bool.and_eq_true_iff.mp checked
      let lowered := lowerFormula env f ⟨child, accepts_iff.mpr ⟨checks.1, claims.1⟩⟩
      let tail := lowerPrefix env fs children claims.2 checks.2
      ⟨lowered.appeal :: tail.appeals,
        List.cons.injEq .. |>.mpr ⟨lowered.claim, tail.claims⟩,
        Bool.and_eq_true_iff.mpr ⟨lowered.tree, tail.checked⟩,
        tail.tailClaims, tail.tailChecked⟩

theorem goalFormulas_children (fs : List Formula) (rest : Goals) :
    goalFormulas (fs.map (fun f => [formulaTerm f]) ++ rest) =
      (goalFormulas rest).map (fun tail => fs.map (literal ∘ formulaTerm) ++ tail) := by
  induction fs with
  | nil =>
      simp only [List.map_nil, List.nil_append]
      cases goalFormulas rest <;> rfl
  | cons f fs ih =>
      rw [List.map_cons, List.cons_append]
      unfold goalFormulas
      rw [List.mapM_cons]
      change (do
        let tail ← goalFormulas (fs.map (fun f => [formulaTerm f]) ++ rest)
        pure (literal (formulaTerm f) :: tail)) =
          (goalFormulas rest).map (fun tail => (f :: fs).map (literal ∘ formulaTerm) ++ tail)
      rw [ih]
      cases goalFormulas rest <;> rfl

theorem shape_old {extras : Extras} {first : Term} {tail : Clause} {rest current : Goals}
    (ok : shapeOk extras ((first :: tail) :: rest) current = true) :
    extras.shapeOk = true ∧ current = childGoals (disjoin (literal first) (tail.map literal)) extras
      ++ rest := by
  simpa only [shapeOk, Bool.and_eq_true, beq_iff_eq] using ok

theorem extras_casesOk {extras : Extras} (ok : extras.shapeOk = true) :
    extras.measure.syntaxOk = true ∧
      extras.cases.all (fun (q, sigmas) => q.syntaxOk && sigmas.all substitutionOk) = true := by
  simp only [Extras.shapeOk, Bool.and_eq_true] at ok
  refine ⟨ok.1.1.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨q, row⟩ mem
  have ⟨hq, hr⟩ := List.of_mem_zip mem
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mp ok.1.1.2 t ht, rfl⟩, List.all_eq_true.mp ok.1.2 row hr⟩

theorem inductionOk_premises {claim : Formula} {extras : Extras} (ok : extras.shapeOk = true) :
    inductionOk claim (premises claim extras) extras.measure extras.cases = true := by
  have ⟨measureOk, casesOk⟩ := extras_casesOk ok
  simp only [inductionOk, measureOk, casesOk, Bool.and_eq_true, decide_eq_true_eq, true_and]
  refine ⟨by simp [premises], ?_, by simp [premises], ?_⟩
  · intro row rowMem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem rowMem)))
  · intro row rowMem sigma sigmaMem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨row, rowMem, List.mem_map_of_mem sigmaMem⟩)))

theorem inductionClaimWf {ctx : Context} {claim : Formula} {extras : Extras}
    {ps : List Appeal} (ordered : ps.map Appeal.claim = premises claim extras)
    (checked : Appeal.checkForest ctx ps = true) : WF ctx claim := by
  cases ps with
  | nil => exact False.elim (by cases ordered)
  | cons basis tail =>
      have h : Checked ctx (basisStep claim extras.cases) :=
        ⟨basis, accepts_iff.mpr ⟨(Bool.and_eq_true_iff.mp checked).1, (List.cons.inj ordered).1⟩⟩
      have wf := h.wf
      unfold basisStep at wf
      cases hq : extras.cases.map Prod.fst with
      | nil =>
          rw [hq] at wf
          exact wf
      | cons head rest =>
          rw [hq] at wf
          exact (Bool.and_eq_true_iff.mp wf).1

structure StepConditions (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Prop where
  source : sourceStepOk ctx extras old current = true
  ordered : goalFormulas current = some (children.map Appeal.claim)
  checked : Appeal.checkForest ctx children = true

def inputsOk (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Bool :=
  sourceStepOk ctx extras old current &&
    (goalFormulas current == some (children.map Appeal.claim)) && Appeal.checkForest ctx children

theorem inputs_iff {ctx : Context} {extras : Extras} {old current : Goals} {children : List Appeal} :
    inputsOk ctx extras old current children = true ↔ StepConditions ctx extras old current children := by
  simp only [inputsOk, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.source, h.ordered⟩, h.checked⟩⟩

structure CompiledFirst (ctx : Context) (claim : Formula) (extras : Extras) (rest : Goals)
    (children : List Appeal) where
  lowered : List Appeal
  premiseClaims : lowered.map Appeal.claim = premises claim extras
  premiseChecked : Appeal.checkForest ctx lowered = true
  headChecked : Level1.level.Accepts ctx
    (.node .induction claim lowered (.induction extras.measure extras.cases)) claim
  restClaims : goalFormulas rest = some ((children.drop (premises claim extras).length).map Appeal.claim)
  restChecked : Appeal.checkForest ctx (children.drop (premises claim extras).length) = true

def CompiledFirst.appeals {ctx : Context} {claim : Formula} {extras : Extras} {rest : Goals}
    {children : List Appeal} (result : CompiledFirst ctx claim extras rest children) : List Appeal :=
  .node .induction claim result.lowered (.induction extras.measure extras.cases) ::
    children.drop (premises claim extras).length

def compileFirst {ctx : Context} {extras : Extras} (env : FormulaEnvironment ctx)
    (first : Term) (tail : Clause) (rest : Goals)
    {current : Goals} (children : List Appeal)
    (ok : StepConditions ctx extras ((first :: tail) :: rest) current children) :
    CompiledFirst ctx (disjoin (literal first) (tail.map literal)) extras rest children :=
  let claim := disjoin (literal first) (tail.map literal)
  let fs := premises claim extras
  have ⟨shape, hcurrent⟩ := shape_old
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.source).1).1).1
  have horder : (goalFormulas rest).map (fun tail => fs.map (literal ∘ formulaTerm) ++ tail) =
      some (children.map Appeal.claim) := by
    have h := ok.ordered
    rw [hcurrent, childGoals, goalFormulas_children] at h
    exact h
  let restFs := (goalFormulas rest).getD []
  have hrest : goalFormulas rest = some restFs := by
    cases h : goalFormulas rest with
    | none => simp [h] at horder
    | some val => simp [restFs, h]
  have ordered : children.map Appeal.claim = fs.map (literal ∘ formulaTerm) ++ restFs := by
    rw [hrest, Option.map_some] at horder
    exact (Option.some.inj horder).symm
  let compiled := lowerPrefix env fs children ordered ok.checked
  have checkStep : Level1.step ctx .induction claim (compiled.appeals.map Appeal.claim)
      (.induction extras.measure extras.cases) = true := by
    rw [compiled.claims]
    exact Bool.and_eq_true_iff.mpr ⟨wf_syntax (inductionClaimWf compiled.claims compiled.checked),
      inductionOk_premises shape⟩
  ⟨compiled.appeals, compiled.claims, compiled.checked,
    accepts_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨checkStep, compiled.checked⟩, rfl⟩,
    compiled.tailClaims ▸ hrest, compiled.tailChecked⟩

def compileStepWith (ctx : Context) (env : FormulaEnvironment ctx) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  match old with
  | (first :: tail) :: rest =>
      if ok : inputsOk ctx extras ((first :: tail) :: rest) current children = true then
        some (compileFirst env first tail rest children (inputs_iff.mp ok)).appeals
      else none
  | _ => none

def compileStep (ctx : Context) (extras : Extras) (old current : Goals)
    (children : List Appeal) : Option (List Appeal) :=
  if ok : builderOk ctx = true then
    compileStepWith ctx (formulaEnvironment ok) extras old current children
  else none

variable {ctx : Context} {env : FormulaEnvironment ctx} {extras : Extras} {old current : Goals} {children prior : List Appeal}

theorem compileStepWith_data (h : compileStepWith ctx env extras old current children = some prior) :
    StepConditions ctx extras old current children ∧
      ∃ (first : Term) (tail : Clause) (rest : Goals)
        (result : CompiledFirst ctx (disjoin (literal first) (tail.map literal)) extras rest children),
        old = (first :: tail) :: rest ∧ prior = result.appeals := by
  cases old with
  | nil => cases h
  | cons clause rest =>
      cases clause with
      | nil => cases h
      | cons first tail =>
          simp only [compileStepWith] at h
          split at h
          next ok =>
            exact ⟨inputs_iff.mp ok, first, tail, rest, _, rfl, (Option.some.inj h).symm⟩
          next => cases h

theorem compileStepWith_complete (env : FormulaEnvironment ctx)
    (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env extras old current children = some prior := by
  have ok := inputs_iff.mpr ⟨source, ordered, checked⟩
  cases old with
  | nil => cases source
  | cons clause rest =>
      cases clause with
      | nil => cases source
      | cons first tail =>
          exact ⟨(compileFirst env first tail rest children (inputs_iff.mp ok)).appeals,
            by simp only [compileStepWith, dite_eq_left ok]⟩

theorem compileStepWith_checked (h : compileStepWith ctx env extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true := by
  obtain ⟨ok, first, tail, rest, result, rfl, rfl⟩ := compileStepWith_data h
  refine ⟨ok.source, ?_, ?_⟩
  · unfold goalFormulas
    rw [List.mapM_cons]
    change (do
      let claims ← goalFormulas rest
      pure (disjoin (literal first) (tail.map literal) :: claims)) = _
    rw [result.restClaims]
    rfl
  · exact Bool.and_eq_true_iff.mpr ⟨(accepts_iff.mp result.headChecked).1, result.restChecked⟩

theorem compileStepWith_induction (h : compileStepWith ctx env extras old current children = some prior) :
    ∃ first rest claim lowered, old = first :: rest ∧ clauseFormula first = some claim ∧
      prior = .node .induction claim lowered (.induction extras.measure extras.cases) ::
        children.drop (premises claim extras).length ∧
      lowered.map Appeal.claim = premises claim extras ∧ Appeal.checkForest ctx lowered = true ∧
      Level1.Derives ctx claim := by
  obtain ⟨_, first, tail, rest, result, rfl, rfl⟩ := compileStepWith_data h
  exact ⟨first :: tail, rest, _, result.lowered, rfl, rfl, rfl, result.premiseClaims,
    result.premiseChecked, level_contract result.headChecked⟩

theorem compileStep_complete (builder : builderOk ctx = true)
    (source : sourceStepOk ctx extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStep ctx extras old current children = some prior := by
  simpa only [compileStep, dite_eq_left builder] using
    compileStepWith_complete (formulaEnvironment builder) source ordered checked

theorem compileStep_checked (h : compileStep ctx extras old current children = some prior) :
    sourceStepOk ctx extras old current = true ∧ builderOk ctx = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true := by
  unfold compileStep at h
  split at h
  next builder =>
    have checks := compileStepWith_checked h
    exact ⟨checks.1, builder, checks.2⟩
  next => cases h

theorem compileStep_induction (h : compileStep ctx extras old current children = some prior) :
    ∃ first rest claim lowered, old = first :: rest ∧ clauseFormula first = some claim ∧
      prior = .node .induction claim lowered (.induction extras.measure extras.cases) ::
        children.drop (premises claim extras).length ∧
      lowered.map Appeal.claim = premises claim extras ∧ Appeal.checkForest ctx lowered = true ∧
      Level1.Derives ctx claim := by
  unfold compileStep at h
  split at h
  next => exact compileStepWith_induction h
  next => cases h

end Silmaril.Milawa.Level11.Induct.Proofs
