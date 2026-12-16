module

import Silmaril.SSA.RestrictiveExits.Counterexample

/-! Public-import checks of the S8 counterexample in Neel Krishnaswami's calculi. -/

open SSA SSA.Ref Silmaril.SSA.RestrictiveExits.Witness
open scoped ProdAlg

example : LEqv direct bound := unrefined

example (T : ThrModel model) :
    (direct.emb T).den () = (bound.emb T).den () :=
  same_tree T ()

example (T : ThrModel model) :
    CDer specs (effects T) (noAx T)
      (.reg .part (tight T) (direct.emb T) (input T) (effects T).one) ∧
    CDer specs (effects T) (noAx T)
      (.reg .part (tight T) (bound.emb T) (input T) (effects T).one) :=
  ⟨(both_on T).1.toCDer, (both_on T).2.toCDer⟩

example (b : Bool) :
    CDer specs (effects outer) (noAx outer)
      (.eqReg b (wide outer) (direct.emb outer) (bound.emb outer) (input outer)) ∧
    ¬ CDer specs (effects outer) (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨wide_eq outer b, separate b _⟩

example (E : CEffAlg inner) :
    ¬ DeterministicRule.Der specs E (noAx inner)
      (.eqReg false (tight inner) (direct.emb inner) (bound.emb inner) (input inner)) :=
  separate_inner_det inner E
