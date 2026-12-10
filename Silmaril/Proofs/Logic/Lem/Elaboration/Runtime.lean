module

public import Silmaril.Logic.Lem.Elaboration.World.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core

variable {u v : World}

theorem runtimeAt {D : TypeModel} (f : Extension u v) (h : u.types = D) :
    @Model.reduct D _ _ f.hom (v.runtimeAt (f.types_eq.trans h)) = u.runtimeAt h := by
  induction f with
  | id => rfl
  | add | install => cases h; rfl
  | comp e f ih ig =>
    exact (congrArg (@Model.reduct D _ _ e.hom) (ig (e.types_eq.trans h))).trans (ih h)

end Silmaril.Logic.Lem.Elaboration.Proofs
