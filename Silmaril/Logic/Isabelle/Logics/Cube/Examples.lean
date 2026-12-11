module

public import Silmaril.Logic.Isabelle.Logics.Cube.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Cube.Examples

open Silmaril.Calculi.LambdaCube PERModel

theorem no_sort_collapse (c : Corner) (p : Profile) :
    ¬ proves c p [] (.beta (.sort .star) (.sort .box)) :=
  fun h => CubeSort.noConfusion ((beta_iff c p _ _).mp h).sort_inj

theorem L2_not_in_LP : ¬ presentation .systemF .source ≤ presentation .lambdaP .source :=
  fun h => Bool.noConfusion ((presentation_le_iff.1 h).1.1 rfl)

theorem guarded_identity :
    proves .systemF .typed [] (.typing [] Corner.polymorphicIdentity Corner.polymorphicIdentityType) :=
  (pts_iff .systemF (.typing [] _ _)).mp Corner.systemF_identity

/-- Concrete PER validity in the nontrivial combinatory term algebra. -/
theorem identity_in_term_model :
    SystemF.Sat termModel (.typing [] Corner.polymorphicIdentity Corner.polymorphicIdentityType) :=
  native_sound SystemF.systemFSemantics (CategoryTheory.Discrete.mk termModel)
    (j := .typing [] _ _) guarded_identity

example : termModel.k ≠ termModel.s := termModel_k_ne_s

theorem guarded_countermodel (c : Corner) :
    ¬ ((rooms.{0} (presentation c .typed)).obj Ground.signature).Sat
      (witness c .typed) (sentence (.typing [] expansion (.sort .box))) :=
  fun h => expansion_not_typed c _
    ((pts_iff c (.typing [] _ _)).1 ((witness_pts_iff c (.typing [] _ _)).1 h))

end Silmaril.Logic.Isabelle.Logics.Cube.Examples
