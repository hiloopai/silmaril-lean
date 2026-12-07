module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement

theorem computed123 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources123 r = some [.slot 412,.slot 172,.slot 173] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.computed123 l

theorem computed122 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources122 r = some [.slot 412,.slot 172,.slot 173] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.computed122 l

theorem supplemental123 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources123 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8123 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.supplemental123 v l deps inputs

theorem supplemental122 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources122 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8110 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.supplemental122 v l deps inputs

theorem computed118 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources118 r = some [.slot 407,.slot 173] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.computed118 l

theorem computed120 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources120 r = some [.slot 412,.slot 172,.slot 173] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.computed120 l

theorem computed116 {r : Scoped.Result} {w f s : ByteArray} (l : Attached r w f s) :
    sources116 r = some [.slot 407,.slot 173,.slot 412,.slot 172] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.computed116 l

theorem supplemental118 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources118 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8101 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.supplemental118 v l deps inputs

theorem supplemental120 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources120 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8106 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.supplemental120 v l deps inputs

theorem supplemental116 {dag asserted wire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (v : Scoped.validate dag asserted wire = some r) (l : Attached r wire full sidecar)
    {support : List Asserted.Source} (deps : sources116 r = some support)
    (inputs : InputsOn r.packet (diagnostic m) support) : Holds r.terms (diagnostic m) 8062 :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi116Supplement.supplemental116 v l deps inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement
