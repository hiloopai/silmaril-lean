module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.EventProjection.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainEventProjection

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Core Core.Dynamics PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- Check that the rooted receipt and exact installed Event inventory have
matching action-ID domains, then construct the bijection in occurrence order. -/
def Static.projectEvents {t : TypedBranch.Capture} {o : Observations} {first : Nat}
    {cert : Skeleton.Certificate t o first u es} {d : Skeleton.Dependencies.Capture}
    {guard : GuardBinding.Capture} {s : Skeleton.Dependencies.StaticActivity cert d guard}
    {m : Skeleton.MemoryAssertions.Capture} {c : Skeleton.ExactRf.Capture}
    (st : Static g u es) (rf : Skeleton.ExactRf.Linked s m c) : Option (EventProjection st) :=
  if hj : (u.rows.map Branch.SkeletonV1.Row.id).Perm (c.ast.rows.map Skeleton.MemoryAssertions.Row.aid) then
    let h : st.eventIds.Perm (List.range Branch.Rows) :=
      st.upstreamDomain.trans (hj.trans (EventProjection.installedRange rf))
    some ⟨⟨st.vertexOfEvent h, st.eventOfVertex h, EventProjection.hit st h, EventProjection.roundTrip st h⟩,
      fun i => (EventProjection.agrees st h _).trans (congrArg (fun j => some j.val) (EventProjection.hit st h i))⟩
  else none

/-- A checked occurrence lookup gives the endpoint equation. The local
vertex may be a read, writer or inactive rank; no ordinal equality is used. -/
theorem EventProjection.endpoint_iff {st : Static g u es} (e : EventProjection st)
    (i : Fin Branch.Rows) (v : Vertex (preexec a l tid)) :
    e.equiv i = v ↔ st.upstreamId v = some i.val := by
  constructor
  · rintro rfl
    exact e.upstream i
  · intro h
    have hv := e.upstream (e.equiv.symm v)
    rw [e.equiv.apply_symm_apply, h] at hv
    rw [show i = e.equiv.symm v from Fin.ext (Option.some.inj hv), e.equiv.apply_symm_apply]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
