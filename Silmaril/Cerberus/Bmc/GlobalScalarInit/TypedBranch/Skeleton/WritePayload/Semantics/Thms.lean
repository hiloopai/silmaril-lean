module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics

variable {s : Branch.Shape} {m : MemoryAssertions.Capture} {p : PointerSupport.Capture} {c : Capture}

/-- The actual initial Common equality forces an unspecified signed-int
load under the two wrappers. No guard, BindLet, or range premise is needed. -/
theorem Attributed.initial (l : Attributed s m p c) (v : Valuation)
    (sat : evalRef v c (common c 0) = some (.bool true)) :
    v.wval 0 = .int (.unspecified signedInt) := initialProof l v sat

variable {t : TypedBranch.Capture} {o : Observations} {n : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o n u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {joint : Dependencies.StaticActivity k d g} {b : TargetBounds.Capture}

/-- The linked installed clauses and actual signed bounds force the specified
prefix/selected-arm value. No equality is inferred for the inactive arm. -/
theorem Attributed.activeWrite (l : Attributed k.shape m p c) (target : TargetBounds.Linked joint m b)
    (v : Valuation) (sat : Holds v c) (bounds : TargetBounds.Holds b v.guard)
    (i : Ordinary) (act : active v i = true) : v.wval (store i).aid = .int (.specified (store i).literal) :=
  activeProof l target v sat bounds i act

/-- Use the same observed activity bit as the ordered location theorem. -/
theorem Attributed.observedWrite (l : Attributed k.shape m p c) (target : TargetBounds.Linked joint m b)
    (v : Valuation) (sat : Holds v c) (bounds : TargetBounds.Holds b v.guard)
    (i : Ordinary) (act : GuardBinding.Semantics.Activity.observed k v.guard (row i) = some (.bool true)) :
    v.wval (store i).aid = .int (.specified (store i).literal) :=
  l.activeWrite target v sat bounds i (by
    simpa [PointerSupport.Semantics.observedActive joint v.pnvi, active] using act)

/-- Typed activity may be supplied through the actual guard/setup slice and
its specified in-range primitive guard read. -/
theorem Attributed.typedWrite (l : Attributed k.shape m p c) (target : TargetBounds.Linked joint m b)
    (v : Valuation) (sat : Holds v c) (bounds : TargetBounds.Holds b v.guard)
    (guard : GuardBinding.Semantics.Holds v.guard g) (reads : Branch.ReadValues)
    (thread : Preexec.ThreadId) (hz : Branch.signed k.shape.global reads.guard)
    (load : GuardBinding.Semantics.observe v.guard joint.link.guardLoad = some (.loaded (.specified reads.guard)))
    (i : Ordinary) (act : (k.shape.fixed thread reads).active (row i) = true) :
    v.wval (store i).aid = .int (.specified (store i).literal) :=
  l.observedWrite target v sat bounds i (act ▸ target.agrees v.guard bounds guard reads thread hz load (row i))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Semantics
