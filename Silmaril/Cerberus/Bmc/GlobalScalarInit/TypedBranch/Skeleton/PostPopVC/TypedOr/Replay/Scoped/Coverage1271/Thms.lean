module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Coverage1271

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (Carriers)
open Parent1281.Native
open Parent1281.Native.Concrete.Parent2 (LinkedTracker)

/-- Both tests are determined by one loaded denotation, not two independent bits. -/
theorem tests (m : Model) (x : SE) :
    (eval m (recognized x) ↔ (loadedDenote m x).isSpecified = true) ∧
    (eval m (recognizedUnspecified x) ↔ (loadedDenote m x).isSpecified = false) :=
  ⟨Iff.rfl,Iff.rfl⟩

/-- The checked native clause needs no asserted slot or effective tracker. -/
theorem sound {dag asserted table : ByteArray} {r : Result}
    (h : validate dag asserted table = some r) (l : Linked r) (m : Model) : eval m clause :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Coverage1271.sound h l m

/-- The three bounded results can be read in the same typed replay assignment.
This does not check the inference at parent 2 or transfer a native query model. -/
theorem together {dag asserted trackerTable coverageTable : ByteArray} {r s : Result}
    (h : validate dag asserted trackerTable = some r) (hc : validate dag asserted coverageTable = some s)
    (coverage : Linked s) {q : Parent1281.Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (other : Carriers String) (base : Concrete.Assignment r.packet other)
    (residual : SE → Bool) (query : Tracked.Holds a (Concrete.model other base) residual) (m : Model) :
    let M := Concrete.model other base
    let d := Concrete.Parent2.coherent l other base
    let shared := Concrete.Parent2.trackerAssignment a M (restrict d m)
    eval shared clause ∧ Replay.Holds r.terms shared 7506 ∧ pnviDenote shared q.aliased ≠ .null :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Coverage1271.together
    h hc coverage l other base residual query m

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271
