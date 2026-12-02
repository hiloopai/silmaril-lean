module

public import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.Equality

@[expose] public section

namespace Silmaril.Milawa.Level11.Fertilize.Proofs

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context} {p : ArityFormula ctx}

/-- A proved equality under the common disjunct, with its exact endpoints. -/
structure TermEquality (p : ArityFormula ctx) (lhs rhs : Term) where
  leftOk : termAt ctx lhs = true
  rightOk : termAt ctx rhs = true
  checked : CheckedAppeal ctx (.por p.val (.pequal lhs rhs))

def TermEquality.left {lhs rhs : Term} (eq : TermEquality p lhs rhs) : ArityTerm ctx :=
  ⟨lhs, eq.leftOk⟩

def TermEquality.right {lhs rhs : Term} (eq : TermEquality p lhs rhs) : ArityTerm ctx :=
  ⟨rhs, eq.rightOk⟩

def reflUnder (env : TransportFacts ctx) (p : ArityFormula ctx) (term : ArityTerm ctx) :
    TermEquality p term.val term.val :=
  ⟨term.property, term.property, Proof.expand p (reflexivity env term)⟩

inductive ArgumentEqualities (p : ArityFormula ctx) : Arguments → Arguments → Type where
  | nil : ArgumentEqualities p .nil .nil
  | cons {x y : Term} {xs ys : Arguments} (head : TermEquality p x y)
      (tail : ArgumentEqualities p xs ys) : ArgumentEqualities p (.cons x xs) (.cons y ys)

inductive BindingEqualities (p : ArityFormula ctx) : Substitution → Substitution → Type where
  | nil : BindingEqualities p [] []
  | cons (name : String) {x y : Term} {xs ys : Substitution} (head : TermEquality p x y)
      (tail : BindingEqualities p xs ys) : BindingEqualities p ((name, x) :: xs) ((name, y) :: ys)

def ArgumentEqualities.bind {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys)
    (formals : List String) :
    BindingEqualities p (formals.zip xs.toList) (formals.zip ys.toList) :=
  match proofs, formals with
  | .nil, [] => .nil
  | .nil, _ :: _ => .nil
  | .cons _ _, [] => .nil
  | .cons first rest, name :: names => .cons name first (rest.bind names)

def BindingEqualities.variable (env : TransportFacts ctx) (name : String)
    (valid : variableName name = true) {xs ys : Substitution}
    (proofs : BindingEqualities p xs ys) :
    TermEquality p ((Term.var name).substitute xs) ((Term.var name).substitute ys) :=
  match proofs with
  | .nil => reflUnder env p (varTerm name valid)
  | .cons key head tail =>
    if eq : name = key then by
      simpa [Term.substitute, List.lookup, eq] using head
    else by
      simpa [Term.substitute, List.lookup, beq_eq_false_iff_ne.mpr eq] using tail.variable env name valid

theorem ArgumentEqualities.leftOk {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys) :
    xs.wellFormed ctx.hasArity (fun _ => true) = true := by
  induction proofs with
  | nil => rfl
  | cons head _ ih => exact Bool.and_eq_true_iff.mpr ⟨head.leftOk, ih⟩

theorem ArgumentEqualities.rightOk {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys) :
    ys.wellFormed ctx.hasArity (fun _ => true) = true := by
  induction proofs with
  | nil => rfl
  | cons head _ ih => exact Bool.and_eq_true_iff.mpr ⟨head.rightOk, ih⟩

def ArgumentEqualities.premises {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys)
    (goal : ArityFormula ctx) : ArityFormula ctx :=
  match proofs with
  | .nil => goal
  | .cons head tail => ¬ᶠ(head.left =ᶠ head.right) ∨ᶠ tail.premises goal

theorem ArgumentEqualities.functionalOk {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys)
    (name : String) (left right : List Term) (asLeft asRight : Arguments)
    (leftEq : asLeft.toList = left.reverse ++ xs.toList)
    (rightEq : asRight.toList = right.reverse ++ ys.toList)
    (goal : ArityFormula ctx)
    (claim : goal.val = .pequal (.call name asLeft) (.call name asRight)) :
    Level1.functionalEqualityOk left right (proofs.premises goal).val = true := by
  induction proofs generalizing left right with
  | nil => simp [premises, claim, Level1.functionalEqualityOk, leftEq, rightEq, Arguments.toList]
  | cons head tail ih =>
    apply ih (head.left.val :: left) (head.right.val :: right)
    · simpa [TermEquality.left, Arguments.toList, List.reverse_cons, List.append_assoc] using leftEq
    · simpa [TermEquality.right, Arguments.toList, List.reverse_cons, List.append_assoc] using rightEq

def ArgumentEqualities.discharge {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys)
    (goal : ArityFormula ctx) (chain : Proof (p ∨ᶠ proofs.premises goal)) : Proof (p ∨ᶠ goal) :=
  match proofs with
  | .nil => chain
  | .cons head tail => tail.discharge goal (Proof.disjoinedMp (a := head.left =ᶠ head.right) head.checked chain)

def callTerm (name : String) (args : Arguments) (named : functionName name = true)
    (arity : ctx.hasArity name args.length = true)
    (wf : args.wellFormed ctx.hasArity (fun _ => true) = true) : ArityTerm ctx :=
  ⟨.call name args, by simp [termAt, Term.wellFormed, named, arity, wf]⟩

def callEquality {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys) (name : String)
    (named : functionName name = true)
    (leftArity : ctx.hasArity name xs.length = true)
    (rightArity : ctx.hasArity name ys.length = true) :
    TermEquality p (.call name xs) (.call name ys) :=
  let lhs := callTerm name xs named leftArity proofs.leftOk
  let rhs := callTerm name ys named rightArity proofs.rightOk
  let goal := lhs =ᶠ rhs
  let chain := proofs.premises goal
  have h : Level1.functionalEqualityOk [] [] chain.val = true :=
    proofs.functionalOk name [] [] xs ys rfl rfl goal rfl
  let rule := CheckedAppeal.leaf .functionalEquality chain.val (by
    simp [Level1.step, formulaSyntax_of_arity chain.property, h, chain.property])
  ⟨lhs.property, rhs.property, proofs.discharge goal (Proof.expand p rule)⟩

def lambdaTerm (formals : List String) (body : Term) (actuals : Arguments)
    (names : formals.all variableName = true) (unique : formals.Nodup)
    (count : formals.length = actuals.length)
    (closed : body.wellFormed ctx.hasArity formals.contains = true)
    (wf : actuals.wellFormed ctx.hasArity (fun _ => true) = true) : ArityTerm ctx :=
  ⟨.lambda formals body actuals, by simp [termAt, Term.wellFormed, names, unique, count, closed, wf]⟩

def beta (formals : List String) (body : Term) (actuals : Arguments)
    (lhs rhs : ArityTerm ctx) (leftEq : lhs.val = .lambda formals body actuals)
    (rightEq : rhs.val = body.substitute (formals.zip actuals.toList)) : Proof (lhs =ᶠ rhs) :=
  let f := lhs =ᶠ rhs
  CheckedAppeal.leaf .betaReduction f.val (by
    have valid := formulaSyntax_of_arity f.property
    have wellFormed := f.property
    change (Formula.pequal lhs.val rhs.val).syntaxOk = true at valid
    change (Formula.pequal lhs.val rhs.val).wellFormed ctx.hasArity = true at wellFormed
    change Level1.step ctx .betaReduction (.pequal lhs.val rhs.val) [] .none = true
    rw [leftEq] at valid wellFormed ⊢
    simp only [Level1.step, valid, wellFormed, Bool.true_and, decide_eq_true_eq]
    exact rightEq.symm)

def lambdaEquality (env : TransportFacts ctx) (formals : List String) (body : Term)
    {xs ys : Arguments} (proofs : ArgumentEqualities p xs ys)
    (names : formals.all variableName = true) (unique : formals.Nodup)
    (leftCount : formals.length = xs.length) (rightCount : formals.length = ys.length)
    (closed : body.wellFormed ctx.hasArity formals.contains = true)
    (bodyEq : TermEquality p (body.substitute (formals.zip xs.toList))
      (body.substitute (formals.zip ys.toList))) :
    TermEquality p (.lambda formals body xs) (.lambda formals body ys) :=
  let lhs := lambdaTerm formals body xs names unique leftCount closed proofs.leftOk
  let rhs := lambdaTerm formals body ys names unique rightCount closed proofs.rightOk
  let leftBeta := beta formals body xs lhs bodyEq.left rfl rfl
  let rightBeta := beta formals body ys rhs bodyEq.right rfl rfl
  let backwards := Proof.mp rightBeta (equalityComm env rhs bodyEq.right)
  let first := transUnder env lhs bodyEq.left bodyEq.right (Proof.expand p leftBeta) bodyEq.checked
  ⟨lhs.property, rhs.property, transUnder env lhs bodyEq.right rhs first (Proof.expand p backwards)⟩

/-- The same congruence traversal handles whole-subterm replacement and the
paired simultaneous substitutions used by beta reduction. -/
inductive Mode (p : ArityFormula ctx) where
  | replace (target replacement : ArityTerm ctx) (eq : Proof (p ∨ᶠ (target =ᶠ replacement)))
  | substitute {xs ys : Substitution} (bindings : BindingEqualities p xs ys)

def Mode.left (mode : Mode p) (term : Term) : Term :=
  match mode with
  | .replace .. => term
  | .substitute (xs := xs) _ => term.substitute xs

def Mode.right (mode : Mode p) (term : Term) : Term :=
  match mode with
  | .replace target replacement _ => replaceTerm target.val replacement.val term
  | .substitute (ys := ys) _ => term.substitute ys

def Mode.argsLeft (mode : Mode p) (args : Arguments) : Arguments :=
  match mode with
  | .replace .. => args
  | .substitute (xs := xs) _ => args.substitute xs

def Mode.argsRight (mode : Mode p) (args : Arguments) : Arguments :=
  match mode with
  | .replace target replacement _ => replaceArgs target.val replacement.val args
  | .substitute (ys := ys) _ => args.substitute ys

def Mode.matches (mode : Mode p) (term : Term) : Bool :=
  match mode with
  | .replace target _ _ => decide (term = target.val)
  | .substitute _ => false

theorem replace_self (term replacement : Term) : replaceTerm term replacement term = replacement := by
  cases term <;> simp [replaceTerm]

def Mode.matched (mode : Mode p) (term : Term) (hit : mode.matches term = true) :
    TermEquality p (mode.left term) (mode.right term) := by
  cases mode with
  | replace target replacement proof =>
    have eq : term = target.val := of_decide_eq_true hit
    subst term
    have result : TermEquality p target.val replacement.val := ⟨target.property, replacement.property, proof⟩
    simpa [Mode.left, Mode.right, replace_self] using result
  | substitute bindings => cases hit

def Mode.variable (env : TransportFacts ctx) (mode : Mode p) (name : String)
    (valid : variableName name = true) (miss : mode.matches (.var name) ≠ true) :
    TermEquality p (mode.left (.var name)) (mode.right (.var name)) := by
  cases mode with
  | replace target replacement proof =>
    have ne : Term.var name ≠ target.val := fun eq => miss (decide_eq_true eq)
    simpa [Mode.left, Mode.right, replaceTerm, ne, varTerm] using reflUnder env p (varTerm name valid)
  | substitute bindings => exact bindings.variable env name valid

def Mode.quote (env : TransportFacts ctx) (mode : Mode p) (value : Object)
    (miss : mode.matches (.quote value) ≠ true) :
    TermEquality p (mode.left (.quote value)) (mode.right (.quote value)) := by
  cases mode with
  | replace target replacement proof =>
    have ne : Term.quote value ≠ target.val := fun eq => miss (decide_eq_true eq)
    simpa [Mode.left, Mode.right, replaceTerm, ne, ArityTerm.quote] using reflUnder env p (.quote ctx value)
  | substitute bindings => exact reflUnder env p (.quote ctx value)

theorem Mode.call_eq (mode : Mode p) (name : String) (args : Arguments)
    (miss : mode.matches (.call name args) ≠ true) :
    mode.left (.call name args) = .call name (mode.argsLeft args) ∧
      mode.right (.call name args) = .call name (mode.argsRight args) := by
  cases mode with
  | replace target replacement proof =>
    have ne : Term.call name args ≠ target.val := fun eq => miss (decide_eq_true eq)
    simp [Mode.left, Mode.right, Mode.argsLeft, Mode.argsRight, replaceTerm, ne]
  | substitute bindings => exact ⟨rfl, rfl⟩

theorem Mode.lambda_eq (mode : Mode p) (formals : List String) (body : Term) (args : Arguments)
    (miss : mode.matches (.lambda formals body args) ≠ true) :
    mode.left (.lambda formals body args) = .lambda formals body (mode.argsLeft args) ∧
      mode.right (.lambda formals body args) = .lambda formals body (mode.argsRight args) := by
  cases mode with
  | replace target replacement proof =>
    have ne : Term.lambda formals body args ≠ target.val := fun eq => miss (decide_eq_true eq)
    simp [Mode.left, Mode.right, Mode.argsLeft, Mode.argsRight, replaceTerm, ne]
  | substitute bindings => exact ⟨rfl, rfl⟩

theorem Mode.cons_eq (mode : Mode p) (t : Term) (ts : Arguments) :
    mode.argsLeft (.cons t ts) = .cons (mode.left t) (mode.argsLeft ts) ∧
      mode.argsRight (.cons t ts) = .cons (mode.right t) (mode.argsRight ts) := by
  cases mode <;> exact ⟨rfl, rfl⟩

structure RewrittenArguments (mode : Mode p) (original : Arguments) where
  proofs : ArgumentEqualities p (mode.argsLeft original) (mode.argsRight original)
  leftLength : (mode.argsLeft original).length = original.length
  rightLength : (mode.argsRight original).length = original.length

mutual
  def rewriteTerm (env : TransportFacts ctx) (mode : Mode p) (term : Term) {scope : String → Bool}
      (wf : term.wellFormed ctx.hasArity scope = true) :
      TermEquality p (mode.left term) (mode.right term) :=
    if hit : mode.matches term = true then mode.matched term hit else
      match term with
      | .var name => mode.variable env name (Bool.and_eq_true_iff.mp wf).1 hit
      | .quote value => mode.quote env value hit
      | .call name args => by
        have h := Bool.and_eq_true_iff.mp wf
        have ⟨named, arity⟩ := Bool.and_eq_true_iff.mp h.1
        let arguments := rewriteArgs env mode args h.2
        have ⟨hl, hr⟩ := mode.call_eq name args hit
        rw [hl, hr]
        exact callEquality arguments.proofs name named
          (arguments.leftLength.symm ▸ arity) (arguments.rightLength.symm ▸ arity)
      | .lambda formals body actuals => by
        simp only [Term.wellFormed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at wf
        obtain ⟨⟨⟨⟨names, unique⟩, count⟩, closed⟩, actualsOk⟩ := wf
        let arguments := rewriteArgs env mode actuals actualsOk
        let bodyEq := rewriteTerm env (.substitute (arguments.proofs.bind formals)) body closed
        have ⟨hl, hr⟩ := mode.lambda_eq formals body actuals hit
        rw [hl, hr]
        exact lambdaEquality env formals body arguments.proofs names unique
          (count.trans arguments.leftLength.symm) (count.trans arguments.rightLength.symm) closed bodyEq

  def rewriteArgs (env : TransportFacts ctx) (mode : Mode p) (args : Arguments) {scope : String → Bool}
      (wf : args.wellFormed ctx.hasArity scope = true) : RewrittenArguments mode args :=
    match args with
    | .nil => by cases mode <;> exact ⟨.nil, rfl, rfl⟩
    | .cons first rest => by
      have ⟨hf, hr⟩ := Bool.and_eq_true_iff.mp wf
      let firstEq := rewriteTerm env mode first hf
      let tail := rewriteArgs env mode rest hr
      have ⟨hl, hr⟩ := mode.cons_eq first rest
      exact ⟨hl.symm ▸ hr.symm ▸ ArgumentEqualities.cons firstEq tail.proofs,
        by rw [hl]; exact congrArg (· + 1) tail.leftLength,
        by rw [hr]; exact congrArg (· + 1) tail.rightLength⟩
end

end Silmaril.Milawa.Level11.Fertilize.Proofs
