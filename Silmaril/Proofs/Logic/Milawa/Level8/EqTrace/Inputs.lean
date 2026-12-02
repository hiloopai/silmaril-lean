module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Compiler
public import Silmaril.Logic.Milawa.Level6.Context.Defs
import Silmaril.Logic.Milawa.Level8.Inference.Thms
import Silmaril.Logic.Milawa.Level8.TraceStep.Thms

public section

namespace Silmaril.Milawa.Level8.EqTrace.Proofs

local infixr:65 " ⋎ " => Formula.por
set_option backward.isDefEq.respectTransparency false

private theorem axiom_mem {ctx : Context} (live : Level6.SourceContext ctx)
    {f : Formula} (gate : f ∈ Level6.Source.axiomGates) :
    decide (f ∈ ctx.axioms) = true :=
  decide_eq_true (live.hasAxiom f gate)

private theorem theorem_mem {ctx : Context} (live : Level6.SourceContext ctx)
    {f : Formula} (gate : f ∈ Level6.Source.theoremGates) :
    decide (f ∈ ctx.theorems) = true :=
  decide_eq_true (live.hasTheorem f gate)

private theorem common_formed {ctx : Context} {box : Hypbox} (wf : box.atbl ctx = true) :
    ∀ f ∈ box.formula.toList, f.wellFormed ctx.hasArity = true :=
  hypbox_formed wf

private theorem under_inputs {ctx : Context} {common : Option Formula} {f : Formula}
    (p : Recipe f) (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true) :
    (p.under common).inputsOk ctx = p.inputsOk ctx := by
  cases common with
  | none => rfl
  | some g => simp [Recipe.under, Recipe.inputsOk, wf g (by simp)]

private theorem insert_inputs {ctx : Context} {a f : Formula}
    (p : Recipe (a ⋎ f)) {b : Formula} (wf : b.wellFormed ctx.hasArity = true) :
    (p.insert b).inputsOk ctx = p.inputsOk ctx := by
  simp [Recipe.insert, Recipe.inputsOk, wf]

theorem cast_inputs (ctx : Context) {f g : Formula} (eq : f = g) (p : Recipe f) :
    (cast (congrArg Recipe eq) p).inputsOk ctx = p.inputsOk ctx := by
  cases eq
  rfl

private theorem transport_inputs (ctx : Context) {α : Type} {a b : α}
    (f : α → Formula) (eq : a = b) (p : Recipe (f a)) :
    (eq ▸ p : Recipe (f b)).inputsOk ctx = p.inputsOk ctx := by
  cases eq
  rfl

private theorem names :
    variableName "X" = true ∧ variableName "Y" = true ∧ variableName "Z" = true ∧
    functionName "NOT" = true ∧ functionName "IF" = true ∧ functionName "EQUAL" = true ∧
    functionName "IFF" = true := by decide +kernel

private theorem quote_syntax (o : Object) : (Term.quote o).syntaxOk = true := rfl

-- The recipe templates only use these three variables and four fixed operators.
local macro "recipe_syntax" live:ident : tactic =>
  `(tactic|
    simp only [Recipe.inputsOk, substitutionOk, List.all_cons, List.all_nil,
      Formula.substitute, Term.substitute, Arguments.substitute, List.lookup,
      String.reduceBEq, Option.getD, quote_syntax, Bool.false_eq_true, ite_false, ite_true,
      Nat.reduceAdd, Prod.fst, Prod.snd,
      Formula.wellFormed, Term.wellFormed, Arguments.wellFormed, Arguments.length,
      termAtbl, relation, relationTerm, relationName, notTerm, negativeIf, literal,
      nilTerm, truthTerm, names.1, names.2.1, names.2.2.1, names.2.2.2.1,
      names.2.2.2.2.1, names.2.2.2.2.2.1, names.2.2.2.2.2.2,
      ($live).arities.notArity, ($live).arities.ifArity, ($live).arities.equalArity,
      ($live).arities.iffArity,
      Bool.true_and, Bool.and_true, Bool.and_eq_true] at * )

-- Dynamic premises come from shaped source terms. Closed leaves are looked up
-- in the inherited gates, with kernel computation on the formula lists.
local macro "recipe_inputs" live:ident : tactic =>
  `(tactic|
    recipe_syntax $live <;> (repeat' apply And.intro) <;> first
      | assumption
      | exact axiom_mem $live (by decide +kernel)
      | exact theorem_mem $live (by decide +kernel))

private theorem reflexivity_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {a : Term} (wa : termAtbl ctx a = true) :
    (reflexivity a).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  unfold reflexivity
  simp only [Recipe.inputsOk, pequalReflexivity]
  recipe_inputs live

private theorem swap_pequal_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} {a b : Term}
    (wc : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true)
    {p : Recipe (under common (.pequal a b))} (hp : p.inputsOk ctx = true) :
    (swapPequal common a b p).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  have sb := Inference.term_syntax_of_atbl wb
  simp only [swapPequal, Recipe.inputsOk, under_inputs _ wc, hp, pequalCommutativity]
  recipe_inputs live

private theorem trans_pequal_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} {a b c : Term}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) (wc : termAtbl ctx c = true)
    {p : Recipe (under common (.pequal a b))} {q : Recipe (under common (.pequal b c))}
    (hp : p.inputsOk ctx = true) (hq : q.inputsOk ctx = true) :
    (transPequal common a b c p q).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  have sb := Inference.term_syntax_of_atbl wb
  have sc := Inference.term_syntax_of_atbl wc
  simp only [transPequal, Recipe.inputsOk, under_inputs _ wf, hp, hq, pequalTransitivity]
  recipe_inputs live

private theorem truth_atbl (ctx : Context) : termAtbl ctx truthTerm = true := rfl

private theorem nil_atbl (ctx : Context) : termAtbl ctx nilTerm = true := rfl

private theorem not_atbl {ctx : Context} (live : Level6.SourceContext ctx)
    {a : Term} (wa : termAtbl ctx a = true) : termAtbl ctx (notTerm a) = true := by
  recipe_syntax live
  exact wa

private theorem relation_atbl {ctx : Context} (live : Level6.SourceContext ctx)
    (mode : Bool) {a b : Term} (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) :
    termAtbl ctx (relationTerm mode a b) = true := by
  cases mode <;> simp only [relationTerm, relationName, binary]
  all_goals
    recipe_syntax live
    exact ⟨wa, wb⟩

private theorem negative_atbl {ctx : Context} (live : Level6.SourceContext ctx)
    (kind : NegativeEncoding) {a : Term} (wa : termAtbl ctx a = true) :
    termAtbl ctx (kind.term a) = true := by
  cases kind <;> simp only [NegativeEncoding.term, binary]
  all_goals
    recipe_syntax live
    exact wa

private theorem standardize_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (kind : NegativeEncoding) {a : Term} (wa : termAtbl ctx a = true) :
    (standardize kind a).inputsOk ctx = true := by
  cases kind with
  | notCall => exact reflexivity_inputs live (not_atbl live wa)
  | ifCall =>
    simp only [standardize]
    apply swap_pequal_inputs live (by simp) (not_atbl live wa) (negative_atbl live .ifCall wa)
    have sa := Inference.term_syntax_of_atbl wa
    simp only [notDefinition]
    recipe_inputs live
  | equalLeft | equalRight | iffLeft | iffRight =>
    have sa := Inference.term_syntax_of_atbl wa
    simp only [standardize, standardization, NegativeEncoding.term, binary]
    all_goals
      recipe_inputs live

theorem swap_relation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} (mode : Bool) {a b : Term}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true)
    {p : Recipe (under common (relation mode a b))} (hp : p.inputsOk ctx = true) :
    (swapRelation common mode a b p).inputsOk ctx = true := by
  unfold swapRelation
  apply trans_pequal_inputs live wf (relation_atbl live mode wb wa)
    (relation_atbl live mode wa wb) (truth_atbl ctx) _ hp
  rw [under_inputs _ wf]
  have sa := Inference.term_syntax_of_atbl wa
  have sb := Inference.term_syntax_of_atbl wb
  cases mode <;> simp only [relationSymmetry, relationTerm, relationName,
    binary]
  all_goals
    recipe_inputs live

private theorem literal_formed {ctx : Context} {a : Term} (wa : termAtbl ctx a = true) :
    (literal a).wellFormed ctx.hasArity = true :=
  show (Formula.pequal a nilTerm).wellFormed ctx.hasArity = true from
    Inference.pequal_formed wa (nil_atbl ctx)

private theorem literal_from_truth_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} {a : Term}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) {p : Recipe (under common (.pequal a truthTerm))}
    (hp : p.inputsOk ctx = true) : (literalFromTruth common a p).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  simp only [literalFromTruth, Recipe.inputsOk, under_inputs _ wf, hp, notTruthOrNotNil]
  recipe_inputs live

private theorem not_truth_from_nil_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {a : Term} (wa : termAtbl ctx a = true) {p : Recipe (.pequal a nilTerm)}
    (hp : p.inputsOk ctx = true) : (notTruthFromNil a p).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  simp only [notTruthFromNil, Recipe.inputsOk, notTruthOrNotNil]
  recipe_inputs live

private theorem negative_disjunction_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (kind : NegativeEncoding) {a : Term} (wa : termAtbl ctx a = true) :
    (negativeDisjunction kind a).inputsOk ctx = true := by
  have wf : ∀ g ∈ (some (literal a)).toList, g.wellFormed ctx.hasArity = true := by
    simpa using literal_formed wa
  have wk := negative_atbl live kind wa
  simp only [negativeDisjunction, Recipe.inputsOk]
  apply literal_from_truth_inputs live wf wk
  apply trans_pequal_inputs live wf wk (not_atbl live wa) (truth_atbl ctx)
  · rw [under_inputs _ wf]
    exact standardize_inputs live kind wa
  · have sa := Inference.term_syntax_of_atbl wa
    simp only [notWhenNil]
    recipe_inputs live

private theorem orient_relation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} (reverse mode : Bool) {a b : Term}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true)
    {p : Recipe (under common (relation mode a b))} (hp : p.inputsOk ctx = true) :
    (orientRelation common reverse mode a b p).inputsOk ctx = true := by
  cases reverse
  · exact hp
  · exact swap_relation_inputs live mode wf wa wb hp

private theorem literal_common_formed {ctx : Context} {a : Term} (wa : termAtbl ctx a = true) :
    ∀ g ∈ (some (literal a)).toList, g.wellFormed ctx.hasArity = true := by
  simpa using literal_formed wa

private theorem direct_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (mode : Bool) (kind : NegativeEncoding) (reverse : Bool) {a b : Term}
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) :
    (Leaf.direct mode a b kind reverse).recipe.inputsOk ctx = true := by
  have wf := literal_common_formed (negative_atbl live kind (relation_atbl live mode wa wb))
  simp only [Leaf.recipe]
  apply orient_relation_inputs live reverse mode wf wa wb
  simp only [Recipe.inputsOk, under_inputs _ wf,
    negative_disjunction_inputs live kind (relation_atbl live mode wa wb), Bool.true_and]
  have sa := Inference.term_syntax_of_atbl wa
  have sb := Inference.term_syntax_of_atbl wb
  cases mode <;> simp only [relationNilOrTruth, relationTerm, relation, relationName, binary]
  all_goals
    recipe_inputs live

private theorem secondary_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (reverse : Bool) {a : Term} (wa : termAtbl ctx a = true) :
    (Leaf.secondary a reverse).recipe.inputsOk ctx = true := by
  have wf := literal_common_formed wa
  have sa := Inference.term_syntax_of_atbl wa
  cases reverse with
  | false =>
    simp only [Leaf.recipe, Recipe.inputsOk, under_inputs _ wf, equalWhenSame, relation, binary]
    recipe_inputs live
  | true =>
    have swapped := swap_pequal_inputs live wf wa (nil_atbl ctx)
      (p := .excludedMiddle (.pequal a nilTerm)) (Inference.pequal_formed wa (nil_atbl ctx))
    simp only [Leaf.recipe, Recipe.inputsOk, swapped, under_inputs _ wf, equalWhenSame, relation, binary]
    recipe_inputs live

private theorem negative_iff_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (kind : NegativeEncoding) (reverse : Bool) {a : Term} (wa : termAtbl ctx a = true) :
    (Leaf.negativeIff a kind reverse).recipe.inputsOk ctx = true := by
  have wf := literal_common_formed (negative_atbl live kind wa)
  simp only [Leaf.recipe]
  apply orient_relation_inputs live reverse true wf wa (truth_atbl ctx)
  simp only [Recipe.inputsOk, under_inputs _ wf, negative_disjunction_inputs live kind wa,
    Bool.true_and, iffTruthWhenNotNil, relation, binary]
  have sa := Inference.term_syntax_of_atbl wa
  recipe_inputs live

private def endsFormed (ctx : Context) (ends : Endpoints) : Prop :=
  termAtbl ctx ends.lhs = true ∧ termAtbl ctx ends.rhs = true

private theorem ends_formed {ctx : Context} {ends : Endpoints} (ok : ends.guard ctx = true) :
    endsFormed ctx ends :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1)

private theorem leaf_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (leaf : Leaf) (wf : endsFormed ctx leaf.ends) : leaf.recipe.inputsOk ctx = true := by
  cases leaf with
  | direct mode a b kind reverse =>
    cases reverse
    · exact direct_inputs live mode kind false wf.1 wf.2
    · exact direct_inputs live mode kind true wf.2 wf.1
  | secondary a reverse =>
    cases reverse
    · exact secondary_inputs live false wf.1
    · exact secondary_inputs live true wf.2
  | negativeIff a kind reverse =>
    cases reverse
    · exact negative_iff_inputs live kind false wf.1
    · exact negative_iff_inputs live kind true wf.2

private theorem disjoin_formed {ctx : Context} {head : Term}
    (wf : termAtbl ctx head = true) (tail : List Term)
    (more : tail.all (termAtbl ctx) = true) :
    (Level1.disjoin (literal head) (tail.map literal)).wellFormed ctx.hasArity = true := by
  induction tail generalizing head with
  | nil => exact literal_formed wf
  | cons next rest ih =>
    obtain ⟨wn, wr⟩ := Bool.and_eq_true_iff.mp more
    exact Bool.and_eq_true_iff.mpr ⟨literal_formed wf, ih wn wr⟩

private theorem selection_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (sel : Selection) (terms : sel.terms.all (termAtbl ctx) = true)
    (ends : endsFormed ctx sel.leaf.ends) : sel.recipe.inputsOk ctx = true := by
  induction sel with
  | here leaf tail =>
    cases tail with
    | nil => exact leaf_inputs live leaf ends
    | cons head rest =>
      obtain ⟨_, more⟩ := Bool.and_eq_true_iff.mp terms
      obtain ⟨wh, wr⟩ := Bool.and_eq_true_iff.mp more
      simpa only [Selection.recipe, insert_inputs _ (disjoin_formed wh rest wr)]
        using leaf_inputs live leaf ends
  | there head next ih =>
    obtain ⟨wh, wn⟩ := Bool.and_eq_true_iff.mp terms
    simp only [Selection.recipe, Recipe.inputsOk, literal_formed wh, Bool.true_and]
    exact ih wn ends

private theorem ordered_hypothesis_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (choice : OrderedHypothesis) (box : choice.box.atbl ctx = true)
    (ends : endsFormed ctx choice.leaf.ends) : choice.recipe.inputsOk ctx = true := by
  cases choice with
  | left selected other =>
    obtain ⟨ws, wo⟩ := Bool.and_eq_true_iff.mp box
    cases other with
    | nil => exact selection_inputs live selected ws ends
    | cons head tail =>
      obtain ⟨wh, wt⟩ := Bool.and_eq_true_iff.mp wo
      simpa only [OrderedHypothesis.recipe, insert_inputs _ (disjoin_formed wh tail wt)]
        using selection_inputs live selected ws ends
  | right other selected =>
    obtain ⟨wo, ws⟩ := Bool.and_eq_true_iff.mp box
    cases other with
    | nil => exact selection_inputs live selected ws ends
    | cons head tail =>
      obtain ⟨wh, wt⟩ := Bool.and_eq_true_iff.mp wo
      simp only [OrderedHypothesis.recipe, Recipe.inputsOk, disjoin_formed wh tail wt, Bool.true_and]
      exact selection_inputs live selected ws ends

private theorem selected_recipe_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {ends : Endpoints} {method : Method} {choice : OrderedHypothesis}
    (wb : box.atbl ctx = true) (we : endsFormed ctx ends)
    (selected : selectHypothesis method ends box = some choice) :
    (selectedRecipe box ends method choice selected).inputsOk ctx = true := by
  obtain ⟨sameBox, sameEnds⟩ := ordered_hypothesis_spec selected
  unfold selectedRecipe
  have eq : (choice.common ⋎ relation choice.leaf.ends.iffp choice.leaf.ends.lhs
      choice.leaf.ends.rhs) = ends.formula box := by
    simp only [Endpoints.formula, ← sameBox, choice.formula_eq, ← sameEnds, under]
  apply (cast_inputs ctx eq choice.recipe).trans
  exact ordered_hypothesis_inputs live choice (sameBox.symm ▸ wb) (sameEnds.symm ▸ we)

private theorem lift_equal_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} {a b : Term}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true)
    {p : Recipe (under common (relation false a b))} (hp : p.inputsOk ctx = true) :
    (liftEqual common a b p).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  have sb := Inference.term_syntax_of_atbl wb
  simp only [liftEqual, Recipe.inputsOk, under_inputs _ wf, hp, iffFromEqual, relation, binary]
  recipe_inputs live

private theorem trans_relation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} (mode : Bool) {a b c : Term}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) (wc : termAtbl ctx c = true)
    {p : Recipe (under common (relation mode a b))} {q : Recipe (under common (relation mode b c))}
    (hp : p.inputsOk ctx = true) (hq : q.inputsOk ctx = true) :
    (transRelation common mode a b c p q).inputsOk ctx = true := by
  have sa := Inference.term_syntax_of_atbl wa
  have sb := Inference.term_syntax_of_atbl wb
  have sc := Inference.term_syntax_of_atbl wc
  cases mode <;> simp only [transRelation, Recipe.inputsOk, under_inputs _ wf, hp, hq,
    relationTransitivity, relation, binary]
  all_goals
    recipe_inputs live

private theorem promote_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} {a b : Term} {fromMode toMode : Bool}
    (valid : (toMode || !fromMode) = true)
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true)
    {p : Recipe (under common (relation fromMode a b))} (hp : p.inputsOk ctx = true) :
    (promote common a b fromMode toMode valid p).inputsOk ctx = true := by
  cases fromMode <;> cases toMode
  · exact hp
  · exact lift_equal_inputs live wf wa wb hp
  · contradiction
  · exact hp

private theorem weakening_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {ends child : Endpoints} (valid : weakeningGuard ends child = true)
    (wf : ∀ g ∈ box.formula.toList, g.wellFormed ctx.hasArity = true) (wc : endsFormed ctx child)
    {p : Recipe (child.formula box)} (hp : p.inputsOk ctx = true) :
    (weakeningRecipe box ends child valid p).inputsOk ctx = true := by
  have fields : (ends.iffp = true ∧ ends.lhs = child.lhs) ∧ ends.rhs = child.rhs := by
    simpa only [weakeningGuard, Bool.and_eq_true, beq_iff_eq] using valid
  unfold weakeningRecipe
  have eq : under box.formula (relation ends.iffp child.lhs child.rhs) = ends.formula box := by
    rw [Endpoints.formula, fields.1.2, fields.2]
  apply (cast_inputs ctx eq _).trans
  exact promote_inputs live _ wf wc.1 wc.2 hp

private theorem orient_first_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (method : Transitivity) {common : Option Formula} {first second : Endpoints} {mode : Bool}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true) (w : endsFormed ctx first)
    {p : Recipe (under common (relation mode first.lhs first.rhs))} (hp : p.inputsOk ctx = true) :
    (method.orientFirst common first second mode p).inputsOk ctx = true := by
  cases method
  · exact hp
  · exact swap_relation_inputs live mode wf w.1 w.2 hp
  · exact hp

private theorem orient_second_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (method : Transitivity) {common : Option Formula} {first second : Endpoints} {mode : Bool}
    (wf : ∀ g ∈ common.toList, g.wellFormed ctx.hasArity = true) (w : endsFormed ctx second)
    {p : Recipe (under common (relation mode second.lhs second.rhs))} (hp : p.inputsOk ctx = true) :
    (method.orientSecond common first second mode p).inputsOk ctx = true := by
  cases method
  · exact hp
  · exact hp
  · exact swap_relation_inputs live mode wf w.1 w.2 hp

private theorem chain_formed {ctx : Context} (method : Transitivity) {first second : Endpoints}
    (w₁ : endsFormed ctx first) (w₂ : endsFormed ctx second) :
    endsFormed ctx (method.chain first second).1 ∧ endsFormed ctx (method.chain first second).2 := by
  cases method
  · exact ⟨w₁, w₂⟩
  · exact ⟨⟨w₁.2, w₁.1⟩, w₂⟩
  · exact ⟨w₁, ⟨w₂.2, w₂.1⟩⟩

private theorem transitivity_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (method : Transitivity) {box : Hypbox} {ends first second : Endpoints}
    (valid : method.guard ends first second = true)
    (wf : ∀ g ∈ box.formula.toList, g.wellFormed ctx.hasArity = true)
    (w₁ : endsFormed ctx first) (w₂ : endsFormed ctx second)
    {p : Recipe (first.formula box)} {q : Recipe (second.formula box)}
    (hp : p.inputsOk ctx = true) (hq : q.inputsOk ctx = true) :
    (method.recipe box ends first second valid p q).inputsOk ctx = true := by
  obtain ⟨left, right⟩ := chain_formed method w₁ w₂
  obtain ⟨hl, hm, hr, _, _⟩ := method.guard_spec valid
  unfold Transitivity.recipe
  have eq : under box.formula (relation ends.iffp (method.chain first second).1.lhs
      (method.chain first second).2.rhs) = ends.formula box := by
    rw [Endpoints.formula, hl, hr]
  apply (cast_inputs ctx eq _).trans
  apply trans_relation_inputs live ends.iffp wf left.1 left.2 right.2
  · exact orient_first_inputs live method wf w₁ (promote_inputs live _ wf w₁.1 w₁.2 hp)
  · apply (transport_inputs ctx (fun term =>
      under box.formula (relation ends.iffp term (method.chain first second).2.rhs)) hm.symm _).trans
    exact orient_second_inputs live method wf w₂ (promote_inputs live _ wf w₂.1 w₂.2 hq)

private def Children.inputs {ctx : Context} {box : Hypbox} :
    {ends : List Endpoints} → Children box ends → Prop
  | _, .nil => True
  | _, @EqTrace.Children.cons _ head _ proof rest =>
    endsFormed ctx head ∧ proof.inputsOk ctx = true ∧ Children.inputs (ctx := ctx) rest

private theorem compile_step_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {ends : Endpoints} {method : Method} {children : List Endpoints}
    (wb : box.atbl ctx = true) (we : endsFormed ctx ends) (proofs : Children box children)
    (checked : Children.inputs (ctx := ctx) proofs) {p : Recipe (ends.formula box)}
    (built : compileStep box ends method proofs = some p) : p.inputsOk ctx = true := by
  have wf := common_formed wb
  cases proofs with
  | nil =>
    simp only [compileStep] at built
    split at built
    · rename_i selected
      cases Option.some.inj built
      exact selected_recipe_inputs live wb we selected
    · contradiction
  | @cons first rest q qs =>
    cases qs with
    | nil =>
      cases method <;> simp only [compileStep] at built <;> try contradiction
      split at built
      · rename_i valid
        cases Option.some.inj built
        exact weakening_inputs live valid wf checked.1 checked.2.1
      · contradiction
    | @cons second rest r rs =>
      cases rs with
      | nil =>
        cases method <;> simp only [compileStep, Option.bind] at built <;> try contradiction
        all_goals
          split at built
          · rename_i valid
            cases Option.some.inj built
            exact transitivity_inputs live _ valid wf checked.1 checked.2.2.1
              checked.2.1 checked.2.2.2.1
          · contradiction
      | cons => contradiction

private theorem tree_ends_formed {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : tree.guard ctx box = true) : endsFormed ctx tree.ends := by
  cases tree
  exact ends_formed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1

mutual
  private theorem tree_inputs {ctx : Context} (live : Level6.SourceContext ctx) {box : Hypbox}
      (wb : box.atbl ctx = true) (tree : Tree) (guard : tree.guard ctx box = true)
      {p : Recipe (tree.ends.formula box)} (built : compileTree box tree = some p) :
      p.inputsOk ctx = true := by
    have we := tree_ends_formed guard
    cases tree with
    | node method ends children =>
      obtain ⟨_, validChildren⟩ := Bool.and_eq_true_iff.mp guard
      cases hc : compileForest box children with
      | none => simp [compileTree, hc, bind, Option.bind] at built
      | some recipes =>
        exact compile_step_inputs live wb we recipes
          (forest_inputs live wb children validChildren hc)
          (by simpa [compileTree, Tree.ends, hc, bind, Option.bind] using built)
  termination_by structural tree

  private theorem forest_inputs {ctx : Context} (live : Level6.SourceContext ctx) {box : Hypbox}
      (wb : box.atbl ctx = true) (trees : List Tree) (guard : forestGuard trees ctx box = true)
      {ps : Children box (trees.map Tree.ends)} (built : compileForest box trees = some ps) :
      Children.inputs (ctx := ctx) ps := by
    cases trees with
    | nil =>
      cases Option.some.inj built
      trivial
    | cons child rest =>
      obtain ⟨validChild, validRest⟩ := Bool.and_eq_true_iff.mp guard
      cases hc : compileTree box child with
      | none => simp [compileForest, hc, bind, Option.bind] at built
      | some p =>
        cases hr : compileForest box rest with
        | none => simp [compileForest, hc, hr, bind, Option.bind] at built
        | some qs =>
          have eq : EqTrace.Children.cons p qs = ps := by
            simpa [compileForest, hc, hr, bind, Option.bind, pure] using built
          subst ps
          exact ⟨tree_ends_formed validChild, tree_inputs live wb child validChild hc,
            forest_inputs live wb rest validRest hr⟩
  termination_by structural trees
end

theorem compile_tree_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {tree : Tree} (guard : sourceGuard ctx box tree = true)
    {p : Recipe (tree.ends.formula box)} (built : compileTree box tree = some p) :
    p.inputsOk ctx = true :=
  let ⟨wb, valid⟩ := Bool.and_eq_true_iff.mp guard
  tree_inputs live wb tree valid built

private theorem non_equal_complement_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (kind : NegativeEncoding) {lhs : Term} (wl : termAtbl ctx lhs = true) :
    (nonEqualComplement lhs kind).inputsOk ctx = true := by
  have wr := negative_atbl live kind wl
  have wn := not_atbl live wl
  have sl := Inference.term_syntax_of_atbl wl
  have sr := Inference.term_syntax_of_atbl wr
  have sn := Inference.term_syntax_of_atbl wn
  have swapped := swap_pequal_inputs live (common := none) (by simp) wr wn (standardize_inputs live kind wl)
  unfold nonEqualComplement
  apply not_truth_from_nil_inputs live (relation_atbl live false wl wr)
  simp only [Recipe.inputsOk, swapped, pequalTransitivity, notUnequal, pequalCommutativity,
    equalWhenDiff, relationTerm, relationName, binary]
  recipe_inputs live

private theorem non_iff_complement_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (kind : NegativeEncoding) {lhs : Term} (wl : termAtbl ctx lhs = true) :
    (nonIffComplement lhs kind).inputsOk ctx = true := by
  have wr := negative_atbl live kind wl
  have sl := Inference.term_syntax_of_atbl wl
  have sr := Inference.term_syntax_of_atbl wr
  unfold nonIffComplement
  apply not_truth_from_nil_inputs live (relation_atbl live true wl wr)
  apply trans_pequal_inputs live (by simp) (relation_atbl live true wl wr)
    (relation_atbl live true wr wl) (nil_atbl ctx)
  · simp only [relationSymmetry, relationTerm, relationName, binary]
    recipe_inputs live
  · apply trans_pequal_inputs live (by simp) (relation_atbl live true wr wl)
      (relation_atbl live true (not_atbl live wl) wl) (nil_atbl ctx)
    · simp only [Recipe.inputsOk, standardize_inputs live kind wl, reflexivity_inputs live wl,
        binaryCongruenceFormula, binary, Bool.true_and]
      recipe_syntax live
      repeat' apply And.intro
      all_goals assumption
    · simp only [iffNotNil, relationTerm, relationName, binary]
      recipe_inputs live

private theorem complement_refutation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    (mode : Bool) (kind : NegativeEncoding) {lhs : Term} (wl : termAtbl ctx lhs = true) :
    (complementRefutation mode lhs kind).inputsOk ctx = true := by
  cases mode
  · exact non_equal_complement_inputs live kind wl
  · exact non_iff_complement_inputs live kind wl

private theorem complementary_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {ends : Endpoints} (wf : endsFormed ctx ends)
    {p : Recipe (.pnot (relation ends.iffp ends.lhs ends.rhs))}
    (built : complementaryRefutation ends = some p) : p.inputsOk ctx = true := by
  unfold complementaryRefutation at built
  split at built
  · rename_i kind guts decoded
    split at built
    · rename_i same
      cases Option.some.inj built
      have eq : kind.term ends.lhs = ends.rhs := same ▸ negative_term decoded
      apply (transport_inputs ctx (fun term => .pnot (relation ends.iffp ends.lhs term)) eq _).trans
      exact complement_refutation_inputs live ends.iffp kind wf.1
    · contradiction
  · contradiction

private theorem constant_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {ends : Endpoints} {p : Recipe (.pnot (relation ends.iffp ends.lhs ends.rhs))}
    (built : constantRefutation ends = some p) : p.inputsOk ctx = true := by
  obtain ⟨lhs, rhs, mode⟩ := ends
  cases mode with
  | true =>
    simp only [constantRefutation] at built
    split at built
    · rename_i eq
      obtain ⟨rfl, rfl⟩ := eq
      cases Option.some.inj built
      simp only [Recipe.inputsOk, relation, binary]
      recipe_inputs live
    · contradiction
  | false =>
    cases lhs <;> cases rhs <;> try contradiction
    case quote.quote a b =>
      simp only [constantRefutation] at built
      split at built
      · rename_i different
        cases Option.some.inj built
        apply not_truth_from_nil_inputs live (relation_atbl live false (a := .quote a) (b := .quote b) rfl rfl)
        have eq : baseEqualFormula a b =
            .pequal (relationTerm false (.quote a) (.quote b)) nilTerm := by
          simp [baseEqualFormula, Object.bool, different, relationTerm, relationName, nilTerm]
        exact (cast_inputs ctx eq (.baseEqual a b)).trans live.arities.equalArity
      · contradiction

private theorem refutation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {ends : Endpoints} (wf : endsFormed ctx ends)
    {p : Recipe (.pnot (relation ends.iffp ends.lhs ends.rhs))}
    (built : refutation ends = some p) : p.inputsOk ctx = true := by
  cases hc : constantRefutation ends with
  | none => exact complementary_inputs live wf (by simpa [refutation, hc] using built)
  | some proof =>
    have eq : proof = p := by simpa [refutation, hc] using built
    exact eq ▸ constant_inputs live hc

theorem refute_relation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {tree : Tree} (guard : sourceGuard ctx box tree = true)
    {p : Recipe (tree.ends.formula box)} (checked : p.inputsOk ctx = true)
    {goal : Formula} {r : Recipe goal}
    (built : refuteRelation box tree.ends p = some ⟨goal, r⟩) : r.inputsOk ctx = true := by
  have wf := tree_ends_formed (Bool.and_eq_true_iff.mp guard).2
  cases hr : refutation tree.ends with
  | none => simp [refuteRelation, hr, bind, Option.bind] at built
  | some refutation =>
    simp only [refuteRelation, hr, bind, Option.bind] at built
    split at built
    · contradiction
    · rename_i found hfound
      cases Option.some.inj built
      have eq : tree.ends.formula box = (goal ⋎ relation tree.ends.iffp tree.ends.lhs tree.ends.rhs) := by
        simp only [Endpoints.formula, hfound, under]
      simp only [closeContradiction, Recipe.inputsOk]
      exact Bool.and_eq_true_iff.mpr ⟨refutation_inputs live wf hr, (cast_inputs ctx eq p).trans checked⟩

end Silmaril.Milawa.Level8.EqTrace.Proofs
