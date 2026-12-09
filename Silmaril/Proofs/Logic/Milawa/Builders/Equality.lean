module

public import Silmaril.Logic.Milawa.Builders.Defs
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Builders.Proofs

open Level1

local infixr:55 " ⋎ " => Formula.por
local infix:65 " ≐ " => Formula.pequal
local prefix:75 "∼" => Formula.pnot

variable {ctx : Context} {p : Formula}

theorem wfEq {a b : Term} (h : FormulaOK ctx (a ≐ b)) : TermOK ctx a ∧ TermOK ctx b :=
  Bool.and_eq_true_iff.mp h

theorem mkWfEq {a b : Term} (ha : TermOK ctx a) (hb : TermOK ctx b) : FormulaOK ctx (a ≐ b) :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem reflexivity (basis : EqualityBasis ctx) {a : Term} (ha : TermOK ctx a) :
    Derives ctx (a ≐ a) := by
  exact instantiate [("X", a)] (axiomEntry rfl basis.reflexivity)
    (by simp [substitutionOk, variableName, syntaxTerm ha]) (mkWfEq ha ha)

theorem contextualSymmetry (basis : EqualityBasis ctx) {a b : Term}
    (d : Derives ctx (p ⋎ (a ≐ b))) : Derives ctx (p ⋎ (b ≐ a)) := by
  obtain ⟨hp, he⟩ := wfOr (derives_wellFormed d)
  obtain ⟨ha, hb⟩ := wfEq he
  have wf : FormulaOK ctx (∼(a ≐ b) ⋎ (b ≐ a)) :=
    Bool.and_eq_true_iff.mpr ⟨he, mkWfEq hb ha⟩
  have instanceProof : Derives ctx (∼(a ≐ b) ⋎ (b ≐ a)) :=
    instantiate [("X", a), ("Y", b)] (theoremEntry rfl basis.symmetry)
      (by simp [substitutionOk, variableName, syntaxTerm ha, syntaxTerm hb]) wf
  exact contextualMP d (expand hp instanceProof)

theorem contextualTransitivity (basis : EqualityBasis ctx) {a b c : Term}
    (d : Derives ctx (p ⋎ (a ≐ b))) (e : Derives ctx (p ⋎ (b ≐ c))) :
    Derives ctx (p ⋎ (a ≐ c)) := by
  obtain ⟨hp, hab⟩ := wfOr (derives_wellFormed d)
  have hbc := (wfOr (derives_wellFormed e)).2
  obtain ⟨ha, hb⟩ := wfEq hab
  have hc := (wfEq hbc).2
  have wf : FormulaOK ctx (∼(a ≐ b) ⋎ ∼(b ≐ c) ⋎ (a ≐ c)) :=
    Bool.and_eq_true_iff.mpr ⟨hab, Bool.and_eq_true_iff.mpr ⟨hbc, mkWfEq ha hc⟩⟩
  have instanceProof : Derives ctx (∼(a ≐ b) ⋎ ∼(b ≐ c) ⋎ (a ≐ c)) :=
    instantiate [("X", a), ("Y", b), ("Z", c)] (theoremEntry rfl basis.transitivity)
      (by simp [substitutionOk, variableName, syntaxTerm ha, syntaxTerm hb, syntaxTerm hc]) wf
  exact contextualMP e (contextualMP d (expand hp instanceProof))

theorem wfIf (arity : ctx.hasArity "IF" 3 = true) {a b c : Term}
    (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    TermOK ctx (ifTerm a b c) := by
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by decide, arity⟩,
      Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr
        ⟨hb, Bool.and_eq_true_iff.mpr ⟨hc, rfl⟩⟩⟩⟩

theorem ifNilInstance (entry : Source.ifNil ∈ ctx.axioms) (arity : ctx.hasArity "IF" 3 = true)
    {a b c : Term} (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    Derives ctx (literal a ⋎ (ifTerm a b c ≐ c)) := by
  have wf : FormulaOK ctx (literal a ⋎ (ifTerm a b c ≐ c)) :=
    Bool.and_eq_true_iff.mpr ⟨mkWfEq ha rfl, mkWfEq (wfIf arity ha hb hc) hc⟩
  have sourceCall := wfIf arity (a := Source.x) (b := Source.y) (c := Source.z) rfl rfl rfl
  have sourceWf : FormulaOK ctx Source.ifNil :=
    Bool.and_eq_true_iff.mpr ⟨rfl, mkWfEq sourceCall (b := Source.z) rfl⟩
  exact instantiate [("X", a), ("Y", b), ("Z", c)] (axiomEntry sourceWf entry)
    (by simp [substitutionOk, variableName, syntaxTerm ha, syntaxTerm hb, syntaxTerm hc]) wf

theorem ifNotNilInstance (entry : Source.ifNotNil ∈ ctx.axioms)
    (arity : ctx.hasArity "IF" 3 = true) {a b c : Term}
    (ha : TermOK ctx a) (hb : TermOK ctx b) (hc : TermOK ctx c) :
    Derives ctx ((a ≐ nilTerm) ⋎ (ifTerm a b c ≐ b)) := by
  have wf : FormulaOK ctx ((a ≐ nilTerm) ⋎ (ifTerm a b c ≐ b)) :=
    Bool.and_eq_true_iff.mpr ⟨mkWfEq ha rfl, mkWfEq (wfIf arity ha hb hc) hb⟩
  have sourceCall := wfIf arity (a := Source.x) (b := Source.y) (c := Source.z) rfl rfl rfl
  have sourceWf : FormulaOK ctx Source.ifNotNil :=
    Bool.and_eq_true_iff.mpr ⟨rfl, mkWfEq sourceCall (b := Source.y) rfl⟩
  exact instantiate [("X", a), ("Y", b), ("Z", c)] (axiomEntry sourceWf entry)
    (by simp [substitutionOk, variableName, syntaxTerm ha, syntaxTerm hb, syntaxTerm hc]) wf

theorem eqArgsLength {as bs : Arguments} (h : EqArgs ctx p as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [Arguments.length, ih]

theorem eqArgsWellFormed {as bs : Arguments} (h : EqArgs ctx p as bs) :
    as.wellFormed ctx.hasArity (fun _ => true) = true ∧
    bs.wellFormed ctx.hasArity (fun _ => true) = true := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons d _ ih =>
    have w := wfEq (wfOr (derives_wellFormed d)).2
    exact ⟨Bool.and_eq_true_iff.mpr ⟨w.1, ih.1⟩, Bool.and_eq_true_iff.mpr ⟨w.2, ih.2⟩⟩

private def argChain : Arguments → Arguments → Formula → Formula
  | .cons a as, .cons b bs, target => ∼(a ≐ b) ⋎ argChain as bs target
  | _, _, target => target

private theorem argChainWf {as bs : Arguments} (h : EqArgs ctx p as bs) {f : Formula}
    (wf : FormulaOK ctx f) : FormulaOK ctx (argChain as bs f) := by
  induction h with
  | nil => exact wf
  | cons head _ ih => exact Bool.and_eq_true_iff.mpr ⟨(wfOr (derives_wellFormed head)).2, ih⟩

private theorem argChainCheck (name : String) {as bs : Arguments} (h : EqArgs ctx p as bs)
    {allAs allBs : Arguments} (left right : List Term)
    (l : allAs.toList = left.reverse ++ as.toList)
    (r : allBs.toList = right.reverse ++ bs.toList) :
    functionalEqualityOk left right (argChain as bs (.call name allAs ≐ .call name allBs)) =
      true := by
  induction h generalizing left right with
  | nil =>
    simp only [Arguments.toList, List.append_nil] at l r
    simp [argChain, functionalEqualityOk, l, r]
  | cons _ _ ih =>
    simp only [argChain, functionalEqualityOk]
    exact ih _ _ (by simpa [Arguments.toList, List.reverse_cons, List.append_assoc] using l)
      (by simpa [Arguments.toList, List.reverse_cons, List.append_assoc] using r)

private theorem applyArguments {as bs : Arguments} (h : EqArgs ctx p as bs) {f : Formula}
    (chain : Derives ctx (p ⋎ argChain as bs f)) : Derives ctx (p ⋎ f) := by
  induction h with
  | nil => exact chain
  | cons head _ ih => exact ih (contextualMP head chain)

theorem congrCall (name : String) (validName : functionName name = true) {as bs : Arguments}
    (arity : ctx.hasArity name as.length = true) (args : EqArgs ctx p as bs)
    (hp : FormulaOK ctx p) : Derives ctx (p ⋎ (.call name as ≐ .call name bs)) := by
  obtain ⟨left, right⟩ := eqArgsWellFormed args
  have wfLeft : TermOK ctx (.call name as) :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨validName, arity⟩, left⟩
  have wfRight : TermOK ctx (.call name bs) := by
    have arity' : ctx.hasArity name bs.length = true := eqArgsLength args ▸ arity
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨validName, arity'⟩, right⟩
  have wf := argChainWf args (mkWfEq wfLeft wfRight)
  apply applyArguments args
  apply expand hp
  apply Derives.step (method := .functionalEquality) (extras := .none) (premises := [])
  · have accept := argChainCheck name args [] [] rfl rfl
    simp [step, syntaxFormula wf, wf, accept]
  · simp

private theorem beta {formals : List String} {body : Term} {actuals : Arguments}
    (wl : TermOK ctx (.lambda formals body actuals))
    (wr : TermOK ctx (body.substitute (formals.zip actuals.toList))) :
    Derives ctx (.lambda formals body actuals ≐ body.substitute (formals.zip actuals.toList)) := by
  have wf := mkWfEq wl wr
  apply Derives.step (method := .betaReduction) (extras := .none) (premises := [])
  · simp [step, syntaxFormula wf, wf]
  · simp

theorem congrLambdaFromBody (basis : EqualityBasis ctx) {formals : List String} {body : Term}
    {as bs : Arguments} (names : formals.all variableName = true)
    (distinct : decide formals.Nodup = true) (length : formals.length = as.length)
    (bodyWf : body.wellFormed ctx.hasArity formals.contains = true) (args : EqArgs ctx p as bs)
    (bodyEq : Derives ctx (p ⋎
      (body.substitute (formals.zip as.toList) ≐ body.substitute (formals.zip bs.toList)))) :
    Derives ctx (p ⋎ (.lambda formals body as ≐ .lambda formals body bs)) := by
  obtain ⟨hp, he⟩ := wfOr (derives_wellFormed bodyEq)
  obtain ⟨wl, wr⟩ := wfEq he
  obtain ⟨left, right⟩ := eqArgsWellFormed args
  have leftOk : TermOK ctx (.lambda formals body as) :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨names, distinct⟩,
        beq_iff_eq.2 length⟩, bodyWf⟩, left⟩
  have rightOk : TermOK ctx (.lambda formals body bs) :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨names, distinct⟩,
        beq_iff_eq.2 (length.trans (eqArgsLength args))⟩, bodyWf⟩, right⟩
  have first := contextualTransitivity basis (expand hp (beta leftOk wl)) bodyEq
  exact contextualTransitivity basis first (contextualSymmetry basis (expand hp (beta rightOk wr)))

theorem zipEquated (basis : EqualityBasis ctx) (hp : FormulaOK ctx p)
    {as bs : Arguments} (args : EqArgs ctx p as bs) (formals : List String)
    (name : String) (nameOk : variableName name = true) :
    Derives ctx (p ⋎ (((formals.zip as.toList).lookup name).getD (.var name) ≐
      ((formals.zip bs.toList).lookup name).getD (.var name))) := by
  have unchanged : Derives ctx (p ⋎ (.var name ≐ .var name)) :=
    expand hp (reflexivity basis (Bool.and_eq_true_iff.mpr ⟨nameOk, rfl⟩))
  induction args generalizing formals with
  | nil => simpa only [Arguments.toList, List.zip_nil_right, List.lookup_nil, Option.getD_none]
      using unchanged
  | cons head _ ih =>
    cases formals with
    | nil => exact unchanged
    | cons first rest =>
      simp only [Arguments.toList, List.zip_cons_cons, List.lookup_cons]
      split
      · exact head
      · exact ih rest

end Silmaril.Milawa.Builders.Proofs
