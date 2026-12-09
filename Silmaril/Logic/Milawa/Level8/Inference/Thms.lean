module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Inference

public section

namespace Silmaril.Milawa.Level8.Inference

open Level1 (Appeal)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

theorem term_syntax_of_atbl {ctx : Context} {term : Term}
    (formed : termAtbl ctx term = true) : term.syntaxOk = true :=
  Proofs.term_syntax_of_atbl formed

theorem commutativity {ctx : Context} {a b : Formula} {proof : Appeal}
    (given : Level1.level.Accepts ctx proof (a ⋎ b)) :
    Level1.level.Accepts ctx (commute a b proof) (b ⋎ a) :=
  Proofs.commutativity given

theorem checked_theorem {ctx : Context} {schema : Formula}
    (inTable : schema ∈ ctx.theorems) (wf : schema.wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (node .theorem schema) schema :=
  Proofs.checked_theorem inTable wf

theorem checked_theoremInstance {ctx : Context} {schema : Formula}
    (inTable : schema ∈ ctx.theorems) (wf : schema.wellFormed ctx.hasArity = true)
    (sigma : Substitution) (substOk : substitutionOk sigma = true)
    (formed : (schema.substitute sigma).wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (theoremInstance schema sigma) (schema.substitute sigma) :=
  Proofs.checked_theoremInstance inTable wf sigma substOk formed

theorem add_hypbox {ctx : Context} (common : Option Formula) {f : Formula} {proof : Appeal}
    (formed : ∀ p ∈ common.toList, p.wellFormed ctx.hasArity = true)
    (given : Level1.level.Accepts ctx proof f) :
    Level1.level.Accepts ctx (addHypbox common proof) (under common f) :=
  Proofs.add_hypbox common formed given

theorem consume_checked {ctx : Context} (common : Option Formula) (a b : Formula)
    (negated : Bool) {fact implication : Appeal}
    (hf : Level1.level.Accepts ctx fact (under common (if negated then ∼a else a)))
    (hi : Level1.level.Accepts ctx implication (under common ((if negated then a else ∼a) ⋎ b))) :
    Level1.level.Accepts ctx (consume common a b negated fact implication) (under common b) :=
  Proofs.consume_checked common a b negated hf hi

theorem base_eval {ctx : Context} {name : String} {args : Arguments} {result : Object}
    (wf : termAtbl ctx (.call name args) = true)
    (evaluated : (args.quoted >>= Level1.baseEval name) = some result) :
    Level1.level.Accepts ctx (node .baseEval (.pequal (.call name args) (.quote result)))
      (.pequal (.call name args) (.quote result)) :=
  Proofs.base_eval wf evaluated

theorem not_t_from_nil {ctx : Context} {term : Term} {proof : Appeal}
    (formed : termAtbl ctx term = true) (fact : notTOrNotNil ∈ ctx.theorems)
    (given : Level1.level.Accepts ctx proof (.pequal term nilTerm)) :
    Level1.level.Accepts ctx (notTFromNil term proof) (∼(.pequal term truthTerm)) :=
  Proofs.not_t_from_nil formed fact given

theorem checked_axiom {ctx : Context} {schema : Formula}
    (inTable : schema ∈ ctx.axioms) (wf : schema.wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (node .axiom schema) schema :=
  Proofs.checked_axiom inTable wf

theorem checked_axiomInstance {ctx : Context} {schema : Formula}
    (inTable : schema ∈ ctx.axioms) (wf : schema.wellFormed ctx.hasArity = true)
    (sigma : Substitution) (substOk : substitutionOk sigma = true)
    (formed : (schema.substitute sigma).wellFormed ctx.hasArity = true) :
    Level1.level.Accepts ctx (axiomInstance schema sigma) (schema.substitute sigma) :=
  Proofs.checked_axiomInstance inTable wf sigma substOk formed

theorem pequal_formed {ctx : Context} {a b : Term}
    (left : termAtbl ctx a = true) (right : termAtbl ctx b = true) :
    (Formula.pequal a b).wellFormed ctx.hasArity = true :=
  Proofs.pequal_formed left right

theorem beta_reduction {ctx : Context} {formals : List String} {body rhs : Term} {args : Arguments}
    (lhsWF : termAtbl ctx (.lambda formals body args) = true)
    (rhsWF : termAtbl ctx rhs = true) (matching : body.substitute (formals.zip args.toList) = rhs) :
    Level1.level.Accepts ctx (node .betaReduction (.pequal (.lambda formals body args) rhs))
      (.pequal (.lambda formals body args) rhs) :=
  Proofs.beta_reduction lhsWF rhsWF matching

theorem relation_from_pequal {ctx : Context} {common : Option Formula} {iffp : Bool} {lhs rhs : Term}
    {proof : Appeal} (commonWF : ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true)
    (arity : ctx.hasArity (if iffp then "IFF" else "EQUAL") 2 = true)
    (lhsWF : termAtbl ctx lhs = true) (rhsWF : termAtbl ctx rhs = true)
    (fact : conversionFact ctx iffp)
    (given : Level1.level.Accepts ctx proof (under common (.pequal lhs rhs))) :
    Level1.level.Accepts ctx (relationFromPequal common iffp lhs rhs proof)
      (under common (relation iffp lhs rhs)) :=
  Proofs.relation_from_pequal commonWF arity lhsWF rhsWF fact given

theorem commute_pequal {ctx : Context} {lhs rhs : Term} {proof : Appeal}
    (lhsWF : termAtbl ctx lhs = true) (rhsWF : termAtbl ctx rhs = true)
    (fact : pequalCommutativity ∈ ctx.theorems)
    (given : Level1.level.Accepts ctx proof (.pequal lhs rhs)) :
    Level1.level.Accepts ctx (commutePequal lhs rhs proof) (.pequal rhs lhs) :=
  Proofs.commute_pequal lhsWF rhsWF fact given

theorem transitive_pequal {ctx : Context} {common : Option Formula} {a b c : Term}
    {first second : Appeal}
    (commonWF : ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true)
    (aWF : termAtbl ctx a = true) (bWF : termAtbl ctx b = true) (cWF : termAtbl ctx c = true)
    (fact : transitivityOfPequal ∈ ctx.theorems)
    (firstOK : Level1.level.Accepts ctx first (under common (.pequal a b)))
    (secondOK : Level1.level.Accepts ctx second (under common (.pequal b c))) :
    Level1.level.Accepts ctx (transitivePequal common a b c first second) (under common (.pequal a c)) :=
  Proofs.transitive_pequal commonWF aWF bWF cWF fact firstOK secondOK

theorem quote_non_nil {ctx : Context} {value : Object}
    (arity : ctx.hasArity "EQUAL" 2 = true) (different : value ≠ .nil)
    (equalFact : equalWhenSame ∈ ctx.axioms) (notTFact : notTOrNotNil ∈ ctx.theorems) :
    Level1.level.Accepts ctx (quoteNonNil value) (literal (.quote value)) :=
  Proofs.quote_non_nil arity different equalFact notTFact

theorem wellFormed_of_accepts {ctx : Context} {f : Formula} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof f) : f.wellFormed ctx.hasArity = true :=
  Proofs.wellFormed_of_accepts accepted

theorem expansion {ctx : Context} {a b : Formula} {proof : Appeal}
    (added : a.wellFormed ctx.hasArity = true) (given : Level1.level.Accepts ctx proof b) :
    Level1.level.Accepts ctx (expand a proof) (a ⋎ b) :=
  Proofs.expansion added given

theorem associativity {ctx : Context} {a b c : Formula} {proof : Appeal}
    (given : Level1.level.Accepts ctx proof (a ⋎ b ⋎ c)) :
    Level1.level.Accepts ctx (assoc a b c proof) ((a ⋎ b) ⋎ c) :=
  Proofs.associativity given

theorem expansion_right {ctx : Context} {a b : Formula} {proof : Appeal}
    (added : b.wellFormed ctx.hasArity = true) (given : Level1.level.Accepts ctx proof a) :
    Level1.level.Accepts ctx (expandRight b proof) (a ⋎ b) :=
  Proofs.expansion_right added given

theorem contraction {ctx : Context} {a : Formula} {proof : Appeal}
    (given : Level1.level.Accepts ctx proof (a ⋎ a)) :
    Level1.level.Accepts ctx (contract a proof) a :=
  Proofs.contraction given

end Silmaril.Milawa.Level8.Inference
