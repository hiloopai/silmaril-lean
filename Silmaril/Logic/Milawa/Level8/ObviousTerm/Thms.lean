module

public import Silmaril.Logic.Milawa.Level8.ObviousTerm.Defs
import Silmaril.Proofs.Logic.Milawa.Level8.ObviousTerm

public section

namespace Silmaril.Milawa.Level8

theorem negativeNil_iff (term : Term) :
    negativeNil term = true ↔ ∃ form : NonquotedObvious, term = form.term :=
  ObviousTerm.Proofs.negativeNil_iff term

theorem NonquotedObvious.obvious (form : NonquotedObvious) : obvious form.term = true := by
  cases form <;> rfl

theorem not_nil_from_t {ctx : Context} {common : Option Formula} {term : Term}
    {proof : Level1.Appeal}
    (commonWF : ∀ p ∈ common.toList, p.wellFormed ctx.hasArity = true)
    (termWF : termAtbl ctx term = true) (fact : Inference.notTOrNotNil ∈ ctx.theorems)
    (accepted : Level1.level.Accepts ctx proof (under common (.pequal term truthTerm))) :
    Level1.level.Accepts ctx (notNilFromT common term proof) (under common (literal term)) :=
  ObviousTerm.Proofs.not_nil_from_t commonWF termWF fact accepted

theorem NonquotedObvious.witness_accepted {ctx : Context} (form : NonquotedObvious)
    (wf : termAtbl ctx form.term = true) (facts : form.Facts ctx) :
    Level1.level.Accepts ctx (obviousWitness form.term) (literal form.term) :=
  ObviousTerm.Proofs.nonquoted_accepted form wf facts

theorem obvious_witness_accepted {ctx : Context} {term : Term}
    (arity : ctx.hasArity "EQUAL" 2 = true) (isObvious : obvious term = true)
    (wf : termAtbl ctx term = true) (facts : ObviousFacts ctx term) :
    Level1.level.Accepts ctx (obviousWitness term) (literal term) :=
  ObviousTerm.Proofs.obvious_accepted arity isObvious wf facts

end Silmaril.Milawa.Level8
