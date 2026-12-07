module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Guard13

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13

/-- The exact installed factor uses one Boolean guard and two typed bindings;
neither equality is supplied as an independent Boolean bit. -/
theorem source_agrees (m : Model) : eval m installed ↔ ¬ eval m guardTerm ∨ Bindings m :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Guard13.source_agrees m

/-- The checked rewrite and its asserted input prove native node 13, with
computed support only slot 130. The premise is about that exact source. -/
theorem sound {dag asserted wire : ByteArray} {r : Result}
    (h : validate dag asserted wire = some r) (l : Linked r wire) (m : Model)
    (source : ¬ eval m guardTerm ∨ Bindings m) : eval m result :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Guard13.sound h l m source

/-- If the guard is independently available, the exact guarded result
specializes to the denial of the disjunction of the two failed bindings.
This theorem does not check the native proof of the guard or node 12. -/
theorem when_guard {dag asserted wire : ByteArray} {r : Result}
    (h : validate dag asserted wire = some r) (l : Linked r wire) (m : Model)
    (source : ¬ eval m guardTerm ∨ Bindings m) (active : eval m guardTerm) : eval m denied :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Guard13.when_guard h l m source active

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13
