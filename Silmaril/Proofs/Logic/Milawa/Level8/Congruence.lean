module

public import Silmaril.Logic.Milawa.Level8.Congruence.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.Congruence.Proofs

open Inference
open Level1 (Appeal Method)
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

private abbrev Formed (ctx : Context) (term : Term) := termAtbl ctx term = true

private abbrev CommonFormed (ctx : Context) (common : Option Formula) :=
  ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true

private abbrev Checked (ctx : Context) (proof : Appeal) (claim : Formula) :=
  Level1.level.Accepts ctx proof claim

private theorem formulaSyntax {ctx : Context} {f : Formula}
    (wf : f.wellFormed ctx.hasArity = true) : f.syntaxOk = true := by
  induction f with
  | pequal a b =>
    exact Bool.and_eq_true_iff.mpr
      ⟨term_syntax_of_atbl (Bool.and_eq_true_iff.mp wf).1,
        term_syntax_of_atbl (Bool.and_eq_true_iff.mp wf).2⟩
  | pnot _ ih => exact ih wf
  | por _ _ ihL ihR =>
    exact Bool.and_eq_true_iff.mpr ⟨ihL (Bool.and_eq_true_iff.mp wf).1, ihR (Bool.and_eq_true_iff.mp wf).2⟩

private theorem leaf {ctx : Context} {f : Formula} {method : Method}
    (ok : Level1.step ctx method f [] .none = true) : Checked ctx (node method f) f :=
  Level1.accepts_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok, rfl⟩, rfl⟩

private theorem instantiate_checked {ctx : Context} {f g : Formula} {proof : Appeal}
    (sigma : Substitution) (substOk : substitutionOk sigma = true)
    (formed : (f.substitute sigma).wellFormed ctx.hasArity = true)
    (given : Checked ctx proof f) (result : f.substitute sigma = g) :
    Checked ctx (instantiate sigma proof) g := by
  obtain ⟨checked, root⟩ := Level1.accepts_iff.mp given
  apply Level1.accepts_iff.mpr
  refine ⟨?_, by
    change proof.claim.substitute sigma = g
    rwa [root]⟩
  simp [instantiate, Appeal.checkTree, Appeal.checkForest, Level1.step, root, checked,
    substOk, formed, formulaSyntax formed]

private theorem axiom_instance {ctx : Context} {f : Formula} (member : f ∈ ctx.axioms)
    (wf : f.wellFormed ctx.hasArity = true) (sigma : Substitution)
    (ok : substitutionOk sigma = true) (g : Formula)
    (result : f.substitute sigma = g) (formed : g.wellFormed ctx.hasArity = true) :
    Checked ctx (axiomInstance f sigma) g := by
  have instanceFormed : (f.substitute sigma).wellFormed ctx.hasArity = true := result ▸ formed
  apply instantiate_checked sigma ok instanceFormed _ result
  apply leaf
  simp [Level1.step, wf, formulaSyntax wf, member]

private theorem theorem_instance {ctx : Context} {f : Formula} (member : f ∈ ctx.theorems)
    (wf : f.wellFormed ctx.hasArity = true) (sigma : Substitution)
    (ok : substitutionOk sigma = true) (g : Formula)
    (result : f.substitute sigma = g) (formed : g.wellFormed ctx.hasArity = true) :
    Checked ctx (theoremInstance f sigma) g := by
  rw [← result] at formed ⊢
  exact checked_theoremInstance member wf sigma ok formed

private theorem pequal_formed {ctx : Context} {a b : Term} (wa : Formed ctx a) (wb : Formed ctx b) :
    (Formula.pequal a b).wellFormed ctx.hasArity = true :=
  Bool.and_eq_true_iff.mpr ⟨wa, wb⟩

private theorem binary_formed {ctx : Context} {name : String} {a b : Term}
    (valid : functionName name = true) (arity : ctx.hasArity name 2 = true)
    (wa : Formed ctx a) (wb : Formed ctx b) : Formed ctx (binary name a b) := by
  simp [Formed, termAtbl, binary, Term.wellFormed, Arguments.wellFormed, Arguments.length, valid, arity,
    show a.wellFormed ctx.hasArity (fun _ => true) = true from wa,
    show b.wellFormed ctx.hasArity (fun _ => true) = true from wb]

private theorem relation_formed {ctx : Context} {mode : Bool} {a b : Term}
    (arity : ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true)
    (wa : Formed ctx a) (wb : Formed ctx b) :
    (relation mode a b).wellFormed ctx.hasArity = true := by
  cases mode
  · exact pequal_formed (binary_formed rfl arity wa wb) rfl
  · exact pequal_formed (binary_formed rfl arity wa wb) rfl

private theorem xy_ok {ctx : Context} {a b : Term} (wa : Formed ctx a) (wb : Formed ctx b) :
    substitutionOk [("X", a), ("Y", b)] = true := by
  simp [substitutionOk, variableName, term_syntax_of_atbl wa, term_syntax_of_atbl wb]

private theorem pequal_from_equal {ctx : Context} {common : Option Formula} {a b : Term}
    {proof : Appeal} (box : CommonFormed ctx common) (wa : Formed ctx a) (wb : Formed ctx b)
    (arity : ctx.hasArity "EQUAL" 2 = true)
    (diff : equalWhenDiff ∈ ctx.axioms) (notNil : notTOrNotNil ∈ ctx.theorems)
    (accepted : Checked ctx proof (under common (relation false a b))) :
    Checked ctx (pequalFromEqual common a b proof) (under common (.pequal a b)) := by
  let comparison := binary "EQUAL" a b
  let isNil := Formula.pequal comparison nilTerm
  have wc : Formed ctx comparison := binary_formed rfl arity wa wb
  have notNilRule := theorem_instance notNil rfl [("X", comparison)]
    (by simp [substitutionOk, variableName, term_syntax_of_atbl wc])
    (∼(relation false a b) ⋎ literal comparison) rfl
    (Bool.and_eq_true_iff.mpr ⟨pequal_formed wc rfl, pequal_formed wc rfl⟩)
  have notNilProof := consume_checked common (relation false a b) (literal comparison) false
    accepted (add_hypbox common box notNilRule)
  have equalRule := axiom_instance diff
    (by simp [equalWhenDiff, Formula.wellFormed, binary, nilTerm, Term.wellFormed,
      Arguments.wellFormed, Arguments.length, functionName, variableName, arity])
    [("X", a), ("Y", b)] (xy_ok wa wb) (.pequal a b ⋎ isNil) rfl
    (Bool.and_eq_true_iff.mpr ⟨pequal_formed wa wb, pequal_formed wc rfl⟩)
  exact consume_checked common isNil (.pequal a b) true notNilProof
    (add_hypbox common box (commutativity equalRule))

private theorem equal_from_pequal {ctx : Context} {common : Option Formula} {a b : Term}
    {proof : Appeal} (box : CommonFormed ctx common) (wa : Formed ctx a) (wb : Formed ctx b)
    (arity : ctx.hasArity "EQUAL" 2 = true) (same : equalWhenSame ∈ ctx.axioms)
    (accepted : Checked ctx proof (under common (.pequal a b))) :
    Checked ctx (equalFromPequal common a b proof) (under common (relation false a b)) := by
  have rule := axiom_instance same
    (Bool.and_eq_true_iff.mpr ⟨rfl, relation_formed arity rfl rfl⟩)
    [("X", a), ("Y", b)] (xy_ok wa wb) (∼(.pequal a b) ⋎ relation false a b) rfl
    (Bool.and_eq_true_iff.mpr ⟨pequal_formed wa wb, relation_formed arity wa wb⟩)
  exact consume_checked common (.pequal a b) (relation false a b) false accepted
    (add_hypbox common box rule)

private theorem iff_from_equal {ctx : Context} {common : Option Formula} {a b : Term}
    {proof : Appeal} (box : CommonFormed ctx common) (wa : Formed ctx a) (wb : Formed ctx b)
    (eqArity : ctx.hasArity "EQUAL" 2 = true) (iffArity : ctx.hasArity "IFF" 2 = true)
    (member : iffFromEqual ∈ ctx.theorems)
    (accepted : Checked ctx proof (under common (relation false a b))) :
    Checked ctx (iffFromEqualProof common a b proof) (under common (relation true a b)) := by
  have rule := theorem_instance member
    (Bool.and_eq_true_iff.mpr ⟨relation_formed eqArity rfl rfl, relation_formed iffArity rfl rfl⟩)
    [("X", a), ("Y", b)] (xy_ok wa wb) (∼(relation false a b) ⋎ relation true a b) rfl
    (Bool.and_eq_true_iff.mpr ⟨relation_formed eqArity wa wb, relation_formed iffArity wa wb⟩)
  exact consume_checked common (relation false a b) (relation true a b) false accepted
    (add_hypbox common box rule)

private structure LambdaFacts (ctx : Context) : Prop where
  refl : reflexivity ∈ ctx.axioms
  symm : pequalSymmetry ∈ ctx.theorems
  trans : pequalTransitivity ∈ ctx.theorems

private theorem reflexive_checked {ctx : Context} {common : Option Formula} {a : Term}
    (box : CommonFormed ctx common) (wa : Formed ctx a) (member : reflexivity ∈ ctx.axioms) :
    Checked ctx (reflexive common a) (under common (.pequal a a)) := by
  exact add_hypbox common box (axiom_instance member rfl [("X", a)]
    (by simp [substitutionOk, variableName, term_syntax_of_atbl wa]) (.pequal a a) rfl
    (pequal_formed wa wa))

private theorem symmetric_checked {ctx : Context} {common : Option Formula} {a b : Term}
    {proof : Appeal} (box : CommonFormed ctx common) (wa : Formed ctx a) (wb : Formed ctx b)
    (member : pequalSymmetry ∈ ctx.theorems)
    (accepted : Checked ctx proof (under common (.pequal a b))) :
    Checked ctx (symmetric common a b proof) (under common (.pequal b a)) := by
  have rule := theorem_instance member rfl [("X", a), ("Y", b)] (xy_ok wa wb)
    (∼(.pequal a b) ⋎ .pequal b a) rfl
    (Bool.and_eq_true_iff.mpr ⟨pequal_formed wa wb, pequal_formed wb wa⟩)
  exact consume_checked common (.pequal a b) (.pequal b a) false accepted
    (add_hypbox common box rule)

private theorem transitive_checked {ctx : Context} {common : Option Formula} {a b c : Term}
    {ab bc : Appeal} (box : CommonFormed ctx common) (wa : Formed ctx a) (wb : Formed ctx b)
    (wc : Formed ctx c) (member : pequalTransitivity ∈ ctx.theorems)
    (left : Checked ctx ab (under common (.pequal a b)))
    (right : Checked ctx bc (under common (.pequal b c))) :
    Checked ctx (transitive common a b c ab bc) (under common (.pequal a c)) := by
  have rule := theorem_instance member rfl [("X", a), ("Y", b), ("Z", c)]
    (by simp [substitutionOk, variableName, term_syntax_of_atbl wa, term_syntax_of_atbl wb,
      term_syntax_of_atbl wc])
    (∼(.pequal a b) ⋎ ∼(.pequal b c) ⋎ .pequal a c) rfl
    (Bool.and_eq_true_iff.mpr ⟨pequal_formed wa wb,
      Bool.and_eq_true_iff.mpr ⟨pequal_formed wb wc, pequal_formed wa wc⟩⟩)
  have next := consume_checked common (.pequal a b) (∼(.pequal b c) ⋎ .pequal a c) false left
    (add_hypbox common box rule)
  exact consume_checked common (.pequal b c) (.pequal a c) false right next

private theorem under_wellFormed {ctx : Context} {common : Option Formula} {f : Formula} {p : Appeal}
    (checked : Checked ctx p (under common f)) : f.wellFormed ctx.hasArity = true := by
  have wf := Level1.derives_wellFormed (Level1.level_contract checked)
  cases common
  · exact wf
  · exact (Bool.and_eq_true_iff.mp wf).2

private def PairChecked (ctx : Context) (common : Option Formula) (pair : Equality) : Prop :=
  Checked ctx pair.proof (under common (.pequal pair.lhs pair.rhs))

private abbrev PairsChecked (ctx : Context) (common : Option Formula) (pairs : List Equality) :=
  ∀ pair ∈ pairs, PairChecked ctx common pair

private theorem leftright_formed {ctx : Context} {common : Option Formula} {pair : Equality}
    (checked : PairChecked ctx common pair) : Formed ctx pair.lhs ∧ Formed ctx pair.rhs :=
  Bool.and_eq_true_iff.mp (under_wellFormed checked)

@[simp] private theorem toList_ofList (terms : List Term) :
    (Arguments.ofList terms).toList = terms := by
  induction terms with
  | nil => rfl
  | cons first rest ih => simp [Arguments.ofList, Arguments.toList, ih]

@[simp] private theorem length_ofList (terms : List Term) :
    (Arguments.ofList terms).length = terms.length := by
  induction terms with
  | nil => rfl
  | cons first rest ih => simp [Arguments.ofList, Arguments.length, ih]

private theorem arguments_formed {ctx : Context} {terms : List Term}
    (formed : ∀ term ∈ terms, Formed ctx term) :
    (Arguments.ofList terms).wellFormed ctx.hasArity (fun _ => true) = true := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨formed head (by simp), ih (fun t mem => formed t (List.mem_cons_of_mem _ mem))⟩

private theorem leftArgs_formed {ctx : Context} {common : Option Formula} {pairs : List Equality}
    (checked : PairsChecked ctx common pairs) :
    (Equality.leftArgs pairs).wellFormed ctx.hasArity (fun _ => true) = true :=
  arguments_formed fun _ mem =>
    let ⟨pair, within, eq⟩ := List.mem_map.mp mem
    eq ▸ (leftright_formed (checked pair within)).1

private theorem rightArgs_formed {ctx : Context} {common : Option Formula} {pairs : List Equality}
    (checked : PairsChecked ctx common pairs) :
    (Equality.rightArgs pairs).wellFormed ctx.hasArity (fun _ => true) = true :=
  arguments_formed fun _ mem =>
    let ⟨pair, within, eq⟩ := List.mem_map.mp mem
    eq ▸ (leftright_formed (checked pair within)).2

private theorem condition_formed {ctx : Context} {common : Option Formula} {goal : Formula}
    (wf : goal.wellFormed ctx.hasArity = true) {pairs : List Equality}
    (checked : PairsChecked ctx common pairs) :
    (condition pairs goal).wellFormed ctx.hasArity = true := by
  induction pairs with
  | nil => exact wf
  | cons pair rest ih =>
    have first := under_wellFormed (checked pair (by simp))
    exact Bool.and_eq_true_iff.mpr
      ⟨first, ih (fun p mem => checked p (List.mem_cons_of_mem _ mem))⟩

private theorem functional_condition (name : String) (pairs : List Equality) (left right : List Term) :
    Level1.functionalEqualityOk left right
      (condition pairs (.pequal (.call name (Arguments.ofList (left.reverse ++ pairs.map Equality.lhs)))
        (.call name (Arguments.ofList (right.reverse ++ pairs.map Equality.rhs))))) = true := by
  induction pairs generalizing left right with
  | nil => simp [condition, Level1.functionalEqualityOk]
  | cons pair rest ih =>
    simpa [condition, Level1.functionalEqualityOk, List.reverse_cons, List.append_assoc] using
      ih (pair.lhs :: left) (pair.rhs :: right)

private theorem consume_arguments {ctx : Context} {common : Option Formula} {goal : Formula}
    {pairs : List Equality} {implication : Appeal} (checked : PairsChecked ctx common pairs)
    (given : Checked ctx implication (under common (condition pairs goal))) :
    Checked ctx (consumeArguments common goal implication pairs) (under common goal) := by
  induction pairs generalizing implication with
  | nil => exact given
  | cons pair rest ih =>
    exact ih (fun p mem => checked p (List.mem_cons_of_mem _ mem))
      (consume_checked common (.pequal pair.lhs pair.rhs) (condition rest goal) false
        (checked pair (by simp)) given)

private theorem named_checked {ctx : Context} {common : Option Formula} {name : String}
    {pairs : List Equality} (box : CommonFormed ctx common)
    (wa : Formed ctx (.call name (Equality.leftArgs pairs)))
    (wb : Formed ctx (.call name (Equality.rightArgs pairs)))
    (checked : PairsChecked ctx common pairs) :
    Checked ctx (namedPequal common name pairs)
      (under common (.pequal (.call name (Equality.leftArgs pairs)) (.call name (Equality.rightArgs pairs)))) := by
  let goal := Formula.pequal (.call name (Equality.leftArgs pairs)) (.call name (Equality.rightArgs pairs))
  have wf : (condition pairs goal).wellFormed ctx.hasArity = true :=
    condition_formed (pequal_formed wa wb) checked
  have patternOk : Level1.functionalEqualityOk [] [] (condition pairs goal) = true := by
    simpa [goal, Equality.leftArgs, Equality.rightArgs] using functional_condition name pairs [] []
  have scheme : Checked ctx (node .functionalEquality (condition pairs goal)) (condition pairs goal) := by
    apply leaf
    simp [Level1.step, wf, formulaSyntax wf, patternOk]
  exact consume_arguments checked (add_hypbox common box scheme)

private theorem binding_zip (side : Equality → Term) (formals : List String) (pairs : List Equality) :
    Bindings.substitution side (formals.zip pairs) = formals.zip (pairs.map side) := by
  induction formals generalizing pairs with
  | nil => rfl
  | cons name rest ih =>
    cases pairs with
    | nil => rfl
    | cons pair tail =>
      exact congrArg (List.cons (name, side pair)) (ih tail)

private theorem beta_checked {ctx : Context} {common : Option Formula}
    {formals : List String} {body : Term} {actuals : Arguments} {result : Term}
    (box : CommonFormed ctx common) (left : Formed ctx (.lambda formals body actuals))
    (right : Formed ctx result) (subst : body.substitute (formals.zip actuals.toList) = result) :
    Checked ctx (addHypbox common (node .betaReduction (.pequal (.lambda formals body actuals) result)))
      (under common (.pequal (.lambda formals body actuals) result)) := by
  apply add_hypbox common box
  apply leaf
  have wf := pequal_formed left right
  simp only [Level1.step, formulaSyntax wf, Bool.true_and]
  exact Bool.and_eq_true_iff.mpr ⟨wf, decide_eq_true subst⟩

private theorem beta_join_checked {ctx : Context} {common : Option Formula} {formals : List String}
    {body : Term} {pairs : List Equality} {bodyProof : Appeal}
    (box : CommonFormed ctx common) (facts : LambdaFacts ctx)
    (wa : Formed ctx (.lambda formals body (Equality.leftArgs pairs)))
    (wb : Formed ctx (.lambda formals body (Equality.rightArgs pairs)))
    (accepted : Checked ctx bodyProof (under common (.pequal
      (body.substitute (Bindings.substitution Equality.lhs (formals.zip pairs)))
      (body.substitute (Bindings.substitution Equality.rhs (formals.zip pairs)))))) :
    Checked ctx (betaJoin common formals body pairs bodyProof)
      (under common (.pequal (.lambda formals body (Equality.leftArgs pairs))
        (.lambda formals body (Equality.rightArgs pairs)))) := by
  have ⟨wleft, wright⟩ := Bool.and_eq_true_iff.mp (under_wellFormed accepted)
  have betaLeft := beta_checked box wa wleft (by simp [binding_zip, Equality.leftArgs])
  have betaRight := beta_checked box wb wright (by simp [binding_zip, Equality.rightArgs])
  have first := transitive_checked box wa wleft wright facts.trans betaLeft accepted
  exact transitive_checked box wa wright wb facts.trans first
    (symmetric_checked box wb wright facts.symm betaRight)

private theorem binding_lookup (side : Equality → Term) (name : String) (bindings : Bindings) :
    (Bindings.substitution side bindings).lookup name = (bindings.lookup name).map side := by
  induction bindings with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    by_cases eq : name == key
    · simp [Bindings.substitution, List.lookup, eq]
    · simpa [Bindings.substitution, List.lookup, eq] using ih

private theorem length_substitute (args : Arguments) (sigma : Substitution) :
    (args.substitute sigma).length = args.length := by
  cases args with
  | nil => rfl
  | cons head rest => simp [Arguments.substitute, Arguments.length, length_substitute rest sigma]
termination_by structural args

private theorem leftArgs_dual (common : Option Formula) (bindings : Bindings) (args : Arguments) :
    Equality.leftArgs (dualArguments common bindings args) =
      args.substitute (Bindings.substitution Equality.lhs bindings) := by
  cases args with
  | nil => rfl
  | cons head rest =>
    exact congrArg (Arguments.cons (head.substitute (Bindings.substitution Equality.lhs bindings)))
      (leftArgs_dual common bindings rest)
termination_by structural args

private theorem rightArgs_dual (common : Option Formula) (bindings : Bindings) (args : Arguments) :
    Equality.rightArgs (dualArguments common bindings args) =
      args.substitute (Bindings.substitution Equality.rhs bindings) := by
  cases args with
  | nil => rfl
  | cons head rest =>
    exact congrArg (Arguments.cons (head.substitute (Bindings.substitution Equality.rhs bindings)))
      (rightArgs_dual common bindings rest)
termination_by structural args

private theorem named_arity_closed {ctx : Context} {name : String} {args : Arguments}
    {scope : String → Bool} (wf : (Term.call name args).wellFormed ctx.hasArity scope = true)
    {sigma : Substitution} (formed : (args.substitute sigma).wellFormed ctx.hasArity (fun _ => true) = true) :
    Formed ctx (.call name (args.substitute sigma)) := by
  simp only [Term.wellFormed, Bool.and_eq_true] at wf
  simpa only [Formed, termAtbl, Term.wellFormed, length_substitute, Bool.and_eq_true] using
    And.intro wf.1 formed

private theorem lambda_arity_closed {ctx : Context} {formals : List String} {body : Term}
    {actuals : Arguments} {scope : String → Bool}
    (wf : (Term.lambda formals body actuals).wellFormed ctx.hasArity scope = true)
    {sigma : Substitution} (formed : (actuals.substitute sigma).wellFormed ctx.hasArity (fun _ => true) = true) :
    Formed ctx (.lambda formals body (actuals.substitute sigma)) := by
  simp only [Term.wellFormed, Bool.and_eq_true] at wf
  simpa only [Formed, termAtbl, Term.wellFormed, length_substitute, Bool.and_eq_true] using
    And.intro wf.1 formed

private abbrev BindingsChecked (ctx : Context) (common : Option Formula) (bindings : Bindings) :=
  ∀ entry ∈ bindings, PairChecked ctx common entry.2

private theorem zip_checked {ctx : Context} {common : Option Formula} {pairs : List Equality}
    (checked : PairsChecked ctx common pairs) (formals : List String) :
    BindingsChecked ctx common (formals.zip pairs) :=
  fun ⟨_, pair⟩ mem => checked pair (List.of_mem_zip mem).2

mutual
  private theorem dual_term_checked {ctx : Context} {common : Option Formula}
      (box : CommonFormed ctx common) (facts : LambdaFacts ctx) (term : Term)
      {scope : String → Bool} (wf : term.wellFormed ctx.hasArity scope = true)
      {bindings : Bindings} (given : BindingsChecked ctx common bindings) :
      Checked ctx (dualTerm common bindings term) (under common (.pequal
        (term.substitute (Bindings.substitution Equality.lhs bindings))
        (term.substitute (Bindings.substitution Equality.rhs bindings)))) := by
    cases term with
    | var name =>
      simp only [dualTerm, Term.substitute, binding_lookup]
      cases found : bindings.lookup name with
      | none =>
        have nameOk := (Bool.and_eq_true_iff.mp wf).1
        have w : Formed ctx (.var name) := Bool.and_eq_true_iff.mpr ⟨nameOk, rfl⟩
        exact reflexive_checked box w facts.refl
      | some pair =>
        obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp found
        exact given (name, pair) (by rw [split]; simp)
    | quote value => exact reflexive_checked box (a := .quote value) rfl facts.refl
    | call name args =>
      have argsOk := (Bool.and_eq_true_iff.mp wf).2
      have pairsOk := dual_arguments_checked box facts args argsOk given
      have left := leftArgs_formed pairsOk
      have right := rightArgs_formed pairsOk
      rw [leftArgs_dual] at left
      rw [rightArgs_dual] at right
      have wl := named_arity_closed wf left
      have wr := named_arity_closed wf right
      rw [← leftArgs_dual common] at wl
      rw [← rightArgs_dual common] at wr
      simpa only [dualTerm, Term.substitute, ← leftArgs_dual common, ← rightArgs_dual common] using
        named_checked box wl wr pairsOk
    | lambda formals body actuals =>
      have ⟨bodyOk, actualsOk⟩ :=
        And.intro (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).2 (Bool.and_eq_true_iff.mp wf).2
      have pairsOk := dual_arguments_checked box facts actuals actualsOk given
      have left := leftArgs_formed pairsOk
      have right := rightArgs_formed pairsOk
      rw [leftArgs_dual] at left
      rw [rightArgs_dual] at right
      have wl := lambda_arity_closed wf left
      have wr := lambda_arity_closed wf right
      rw [← leftArgs_dual common] at wl
      rw [← rightArgs_dual common] at wr
      have bodyProof := dual_term_checked box facts body bodyOk (zip_checked pairsOk formals)
      simpa only [dualTerm, Term.substitute, ← leftArgs_dual common, ← rightArgs_dual common] using
        beta_join_checked box facts wl wr bodyProof

  private theorem dual_arguments_checked {ctx : Context} {common : Option Formula}
      (box : CommonFormed ctx common) (facts : LambdaFacts ctx) (args : Arguments)
      {scope : String → Bool} (wf : args.wellFormed ctx.hasArity scope = true)
      {bindings : Bindings} (given : BindingsChecked ctx common bindings) :
      PairsChecked ctx common (dualArguments common bindings args) := by
    intro pair mem
    cases args with
    | nil => exact False.elim (List.not_mem_nil mem)
    | cons head tail =>
      have ⟨headOk, tailOk⟩ := Bool.and_eq_true_iff.mp wf
      simp only [dualArguments, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact dual_term_checked box facts head headOk given
      · exact dual_arguments_checked box facts tail tailOk given pair mem
end

private theorem head_apply (head : Head) (args : Arguments) :
    head.kind.head? (head.apply args) = some head := by
  cases head <;> rfl

private theorem head_kind {kind : Kind} {lhs : Term} {head : Head}
    (found : kind.head? lhs = some head) : head.kind = kind := by
  cases kind <;> cases lhs <;> simp [Kind.head?] at found <;> (subst head; rfl)

theorem recognizes_iff (step : Step) : step.recognizes = true ↔ step.FieldsMatch := by
  unfold Step.recognizes Step.FieldsMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', and_assoc]
  constructor
  · rintro ⟨extras, children, endpoints⟩
    cases found : step.kind.head? step.target.lhs with
    | none => simp [found] at endpoints
    | some head =>
      have eqs : step.target.lhs = head.apply step.leftArgs ∧
          step.target.rhs = head.apply step.rightArgs := by
        simpa [found] using endpoints
      exact ⟨extras, children, head, head_kind found, eqs⟩
  · rintro ⟨extras, children, head, kind, lhs, rhs⟩
    have found : step.kind.head? step.target.lhs = some head := by
      rw [← kind, lhs, head_apply]
    exact ⟨extras, children, by rw [found]; simp [lhs, rhs]⟩

theorem sourceGuard_iff (step : Step) (ctx : Context) :
    step.sourceGuard ctx = true ↔
      step.FieldsMatch ∧ step.target.atbl ctx = true ∧ ∀ child ∈ step.children, child.atbl ctx = true := by
  simp [Step.sourceGuard, recognizes_iff, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem reductionGuard_iff (step : Step) (ctx : Context) :
    step.reductionGuard ctx = true ↔ step.sourceGuard ctx = true ∧ step.Requirements ctx := by
  cases kind : step.kind <;> cases mode : step.target.iffp <;> cases children : step.children <;>
    simp [Step.reductionGuard, Step.Requirements, Step.BuilderFacts, kind, mode, children,
      Bool.and_eq_true, and_assoc, and_left_comm, and_comm]

theorem source_arities {ctx : Context} {step : Step} (guard : step.sourceGuard ctx = true) :
    (∃ name, step.kind = .equivByArgs ∧ step.target.lhs = .call name step.leftArgs ∧
      step.target.rhs = .call name step.rightArgs ∧ ctx.hasArity name step.children.length = true) ∨
    (∃ formals body, step.kind = .lambdaEquivByArgs ∧
      step.target.lhs = .lambda formals body step.leftArgs ∧
      step.target.rhs = .lambda formals body step.rightArgs ∧ formals.length = step.children.length) := by
  obtain ⟨⟨_, _, head, kind, lhs, rhs⟩, atbl, _⟩ := (sourceGuard_iff step ctx).mp guard
  have wf : Formed ctx step.target.lhs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp atbl).1).2
  rw [lhs] at wf
  cases head with
  | named name =>
    have arity := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).2
    exact Or.inl ⟨name, kind.symm, lhs, rhs, by simpa [Step.leftArgs] using arity⟩
  | lambda formals body =>
    have arity := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).1).2
    exact Or.inr ⟨formals, body, kind.symm, lhs, rhs, by simpa [Step.leftArgs] using arity⟩

private theorem clause_formed {ctx : Context} {terms : List Term}
    (formed : ∀ t ∈ terms, Formed ctx t) : CommonFormed ctx (clause terms) := by
  cases terms with
  | nil => simp [CommonFormed, clause]
  | cons head tail =>
    have disjunction : ∀ t ∈ head :: tail, (literal t).wellFormed ctx.hasArity = true :=
      fun t mem => pequal_formed (formed t mem) rfl
    have disjoinOk (f : Formula) (fs : List Formula) (hf : f.wellFormed ctx.hasArity = true)
        (rest : ∀ g ∈ fs, g.wellFormed ctx.hasArity = true) :
        (Level1.disjoin f fs).wellFormed ctx.hasArity = true := by
      induction fs generalizing f with
      | nil => exact hf
      | cons g gs ih =>
        exact Bool.and_eq_true_iff.mpr ⟨hf, ih g (rest g (by simp)) (fun p mem => rest p (by simp [mem]))⟩
    intro f mem
    simp only [clause, Option.toList, List.mem_singleton] at mem
    rw [mem]
    apply disjoinOk _ _ (disjunction head (by simp))
    intro g within
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp within
    exact disjunction t (List.mem_cons_of_mem _ ht)

private theorem hypbox_formed {ctx : Context} {box : Hypbox} (atbl : box.atbl ctx = true) :
    CommonFormed ctx box.formula := by
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp atbl
  have hl := clause_formed (List.all_eq_true.mp left)
  have hr := clause_formed (List.all_eq_true.mp right)
  cases el : clause box.left <;> cases er : clause box.right
  · simp [CommonFormed, Hypbox.formula, el, er]
  · simpa only [Hypbox.formula, el, er] using hr
  · simpa only [Hypbox.formula, el, er] using hl
  · rename_i l r
    intro f mem
    have he : f = l ⋎ r := by simpa [Hypbox.formula, el, er] using mem
    subst f
    exact Bool.and_eq_true_iff.mpr ⟨hl l (by simp [el]), hr r (by simp [er])⟩

private theorem ordered_arguments {ctx : Context} {common : Option Formula}
    {children : List TraceHeader} {proofs : List Appeal}
    (claims : proofs.map Appeal.claim = children.map TraceHeader.formula)
    (forest : Appeal.checkForest ctx proofs = true)
    (convert : ∀ child ∈ children, ∀ proof, Checked ctx proof child.formula →
      Checked ctx (pequalFromEqual common child.lhs child.rhs proof)
        (under common (.pequal child.lhs child.rhs))) :
    let pairs := children.zipWith (fun (child : TraceHeader) proof =>
      ⟨child.lhs, child.rhs, pequalFromEqual common child.lhs child.rhs proof⟩) proofs
    pairs.map Equality.lhs = children.map TraceHeader.lhs ∧
      pairs.map Equality.rhs = children.map TraceHeader.rhs ∧ PairsChecked ctx common pairs := by
  induction children generalizing proofs with
  | nil => simp [List.zipWith, PairsChecked]
  | cons child rest ih =>
    cases proofs with
    | nil => simp at claims
    | cons proof tail =>
      have ⟨headClaim, tailClaims⟩ := List.cons.inj claims
      have ⟨headCheck, tailCheck⟩ := Bool.and_eq_true_iff.mp forest
      have head := convert child (by simp) proof (Level1.accepts_iff.mpr ⟨headCheck, headClaim⟩)
      obtain ⟨left, right, checked⟩ := ih tailClaims tailCheck
        (fun c mem => convert c (List.mem_cons_of_mem _ mem))
      refine ⟨congrArg (List.cons child.lhs) left, congrArg (List.cons child.rhs) right, ?_⟩
      intro pair mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact head
      · exact checked pair mem

private theorem lambda_body_formed {ctx : Context} {formals : List String} {body : Term}
    {args : Arguments} (formed : Formed ctx (.lambda formals body args)) :
    body.wellFormed ctx.hasArity formals.contains = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).1).2

theorem witness_accepted {ctx : Context} {step : Step} {proofs : List Appeal}
    (guard : step.reductionGuard ctx = true) (children : step.OrderedChildren ctx proofs) :
    ∃ appeal, step.witness proofs = some appeal ∧ Level1.level.Accepts ctx appeal step.target.formula := by
  obtain ⟨source, eqArity, iffArity, same, convert, iffFact, lambdaFacts⟩ := (reductionGuard_iff step ctx).mp guard
  obtain ⟨⟨_, matching, head, kind, lhs, rhs⟩, atbl, childrenAtbl⟩ := (sourceGuard_iff step ctx).mp source
  let common := step.target.box.formula
  have ⟨boxAndLeft, wb⟩ := Bool.and_eq_true_iff.mp atbl
  have ⟨boxAtbl, wa⟩ := Bool.and_eq_true_iff.mp boxAndLeft
  have box := hypbox_formed boxAtbl
  have found : step.kind.head? step.target.lhs = some head := by rw [← kind, lhs, head_apply]
  obtain ⟨left, right, checked⟩ := ordered_arguments (common := common) children.1 children.2
    (fun child mem proof premise => by
      obtain ⟨mode, hypbox⟩ := matching child mem
      have given : Checked ctx proof (under common (relation false child.lhs child.rhs)) := by
        simpa only [TraceHeader.formula, mode, hypbox] using premise
      have ⟨boxAndLeft, wr⟩ := Bool.and_eq_true_iff.mp (childrenAtbl child mem)
      have ⟨_, wl⟩ := Bool.and_eq_true_iff.mp boxAndLeft
      have facts := convert (fun empty => by simp [empty] at mem)
      exact pequal_from_equal box wl wr eqArity facts.1 facts.2 given)
  let pairs := step.argumentProofs proofs
  have leftArgs : Equality.leftArgs pairs = step.leftArgs := congrArg Arguments.ofList left
  have rightArgs : Equality.rightArgs pairs = step.rightArgs := congrArg Arguments.ofList right
  let pequal := match head with
    | .named name => namedPequal common name pairs
    | .lambda formals body => betaJoin common formals body pairs (dualTerm common (formals.zip pairs) body)
  have eqProof : Checked ctx pequal (under common (.pequal step.target.lhs step.target.rhs)) := by
    rw [lhs, rhs, ← leftArgs, ← rightArgs]
    rw [lhs, ← leftArgs] at wa
    rw [rhs, ← rightArgs] at wb
    cases head with
    | named name => exact named_checked box wa wb checked
    | lambda formals body =>
      have ⟨refl, symm, trans⟩ := lambdaFacts kind.symm
      let facts : LambdaFacts ctx := ⟨refl, symm, trans⟩
      exact beta_join_checked box facts wa wb
        (dual_term_checked box facts body (lambda_body_formed wa) (zip_checked checked formals))
  let equal := equalFromPequal common step.target.lhs step.target.rhs pequal
  have eqAccepted := equal_from_pequal box wa wb eqArity same eqProof
  cases mode : step.target.iffp with
  | false =>
    exact ⟨equal, by simp [Step.witness, found, mode, equal, common, pairs, pequal]; rfl, by
      simpa only [TraceHeader.formula, mode] using eqAccepted⟩
  | true =>
    exact ⟨iffFromEqualProof common step.target.lhs step.target.rhs equal, by
      simp [Step.witness, found, mode, equal, common, pairs, pequal]; rfl, by
      simpa only [TraceHeader.formula, mode] using iff_from_equal box wa wb eqArity (iffArity mode) (iffFact mode) eqAccepted⟩

end Silmaril.Milawa.Level8.Congruence.Proofs
