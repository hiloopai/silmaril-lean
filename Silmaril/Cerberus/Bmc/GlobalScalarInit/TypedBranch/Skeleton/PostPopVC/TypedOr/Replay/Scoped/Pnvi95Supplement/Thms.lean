module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement

/-- Explicit reconstruction from the attached slot 172, not a replay rule. -/
theorem reconstruct103 (m : Model) {r : Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) (h : InputsOn r.packet m [.slot 172]) : Replay.Holds r.terms m 8099 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement.reconstruct103 m l h

/-- Explicit reconstruction from the attached slot 173, not a replay rule. -/
theorem reconstruct104 (m : Model) {r : Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) (h : InputsOn r.packet m [.slot 173]) : Replay.Holds r.terms m 8101 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement.reconstruct104 m l h

theorem computed97 {r : Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) : sources97 r = some [.slot 406,.slot 172,.slot 173] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement.computed97 l

theorem computed95 {r : Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) : sources95 r = some [.slot 406,.slot 172,.slot 173] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement.computed95 l

/-- A supported reconstruction of 97 in the replay interpretation. The
supplement does not add 97, 103, or 104 to the checked native table. -/
theorem reconstruct97 {dag asserted checkedWire full sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted checkedWire = some r) (l : Attached r checkedWire full sidecar)
    {support : List Asserted.Source} (hs : sources97 r = some support)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 8090 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement.reconstruct97 h l hs inputs

/-- A supported reconstruction through the ordered unit resolution of 95.
No claim is made that the native solver's inputs satisfy these premises. -/
theorem reconstruct95 {dag asserted checkedWire full sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted checkedWire = some r) (l : Attached r checkedWire full sidecar)
    {support : List Asserted.Source} (hs : sources95 r = some support)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 8087 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement.reconstruct95 h l hs inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement
