module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Coverage1271

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open TypedOr Replay Scoped
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (Carriers)
open Parent1281.Native
open Parent1281.Native.Concrete.Parent2 (LinkedTracker)

theorem sound {dag asserted table : ByteArray} {r : Scoped.Result}
    (h : Scoped.validate dag asserted table = some r) (l : Scoped.Coverage1271.Linked r) (m : Model) :
    eval m Scoped.Coverage1271.clause := by
  have inputs : InputsOn r.packet m r.sources := by simp [InputsOn,l.support]
  obtain ⟨t,ht,held⟩ := validate_sound_on h inputs
  rw [l.conclusion] at ht
  cases ht
  exact held

theorem together {dag asserted trackerTable coverageTable : ByteArray} {r s : Scoped.Result}
    (h : Scoped.validate dag asserted trackerTable = some r) (hc : Scoped.validate dag asserted coverageTable = some s)
    (coverage : Scoped.Coverage1271.Linked s) {q : Parent1281.Linked r} {a : Tracked.Attachment q}
    (l : LinkedTracker a) (other : Carriers String) (base : Concrete.Assignment r.packet other)
    (residual : SE → Bool) (query : Tracked.Holds a (Concrete.model other base) residual) (m : Model) :
    let M := Concrete.model other base
    let d := Concrete.Parent2.coherent l other base
    let shared := Concrete.Parent2.trackerAssignment a M (restrict d m)
    eval shared Scoped.Coverage1271.clause ∧ Replay.Holds r.terms shared 7506 ∧ pnviDenote shared q.aliased ≠ .null :=
  ⟨sound hc coverage _, Concrete.Parent2.both h l other base residual query m⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Coverage1271
