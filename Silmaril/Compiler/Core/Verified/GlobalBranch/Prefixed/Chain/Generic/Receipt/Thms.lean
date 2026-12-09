module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainUpstreamReceipt

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Core Core.Dynamics Preexec PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- Success covers both static domains bijectively; `aligned`, `checkedSites`
and the order fields of `Static` retain the rooted and relation evidence. -/
theorem Static.bijective (k : Static g u es) :
    (∀ id ∈ u.rows.map Branch.SkeletonV1.Row.id, ∃! b, b ∈ k.bindings ∧ b.1.aid = id) ∧
    (∀ id ∈ ids (preexec a l tid), ∃! b, b ∈ k.bindings ∧ b.2.aid = id) := bijectiveProof k

theorem Static.upstreamId_total (k : Static g u es) (v : Vertex (preexec a l tid)) :
    (k.upstreamId v).isSome = true := upstreamIdTotalProof k v

/-- Every checked vertex has one captured observation at its mapped ID,
including the inactive alternative and the unspecified Create. -/
theorem Sample.agrees {k : Static g u es} {m : Skeleton.Projected.Capture} {r : Skeleton.Enumerator.Capture}
    {c : Skeleton.CatSource.Capture} {d : Skeleton.Dependencies.Capture} {n : Nat}
    (s : Sample k m r c d n) (v : Vertex (preexec a l tid)) :
    ∃ id value, k.upstreamId v = some id ∧ expected g v = some value ∧ observed s.execution id = some value :=
  observedProof s v

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
