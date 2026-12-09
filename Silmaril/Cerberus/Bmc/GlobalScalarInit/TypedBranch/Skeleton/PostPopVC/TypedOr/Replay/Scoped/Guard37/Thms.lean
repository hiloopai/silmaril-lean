module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37

/-- Native row 37 in the very wire that checks 13. Its local hypothesis is
not discharged here, and it is not a proof of the positive guard at 16. -/
theorem sound {dag asserted wire : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire)
    (inputs : InputsOn r.packet m [.slot 397])
    (localGuard : Replay.Holds r.terms m 359) : Replay.Holds r.terms m 7592 :=
  validate_row h site.resultRow (by intro a ha; simp at ha; subst a; exact localGuard) inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37
