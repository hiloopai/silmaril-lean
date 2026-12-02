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

end Silmaril.Milawa.Level8.Inference
