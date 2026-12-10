module

public import Silmaril.Logic.Lem.Recursion.Examples
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

/-! # Using termination certificates in both target rooms -/

public section

namespace Silmaril.Logic.Lem.Recursion.Examples

open Core

attribute [local instance] TypeModel.unit

open Ackermann in
example : ∀ e ∈ group.isabelleEquations,
    e.holds (ToIsabelle.expand ⟨TypeModel.unit, (group.extendWF model order decreases).sum builtinModel⟩) :=
  (group.isabelle_iff _).mpr (group.extendWF_valid model order decreases)

example (N : Model (Data.fragment.sum loopSig.fragment)) (old : N.reduct Hom.left = Data.model) :
    ¬ ∀ e ∈ (loop true).isabelleEquations, e.holds (ToIsabelle.expand ⟨TypeModel.unit, N.sum builtinModel⟩) :=
  fun h => loop_impossible N old (((loop true).isabelle_iff N).mp h)

open HOL4.FromLem Suffix in
example {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (target builtins sig) H) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model H, Standard B N.families ∧
      Agrees L ((group.checkedExtend checked builtinModel).sum builtinModel) N ∧
      ∀ e ∈ group.hol4Equations L, (HOL4.room H).Sat (.mk N) e :=
  (group.checkedExtend_valid checked builtinModel).hol4_realize sep inj

end Silmaril.Logic.Lem.Recursion.Examples
