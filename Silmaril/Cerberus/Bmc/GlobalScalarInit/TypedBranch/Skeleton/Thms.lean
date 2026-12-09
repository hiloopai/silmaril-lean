module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton

variable {c : Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}

/-- Each emitted row and each typed carrier action has exactly one binding.
`Certificate.proved` identifies that binding's scope, path, origin and location
and transports both the projected and raw relations under its ID map. -/
theorem Certificate.bijective (k : Certificate c o first u es) :
    (∀ id ∈ u.rows.map Branch.SkeletonV1.Row.id, ∃! b, b ∈ k.bindings ∧ b.1.aid = id) ∧
    (∀ id ∈ Branch.carrier k.shape.global k.shape.body, ∃! b, b ∈ k.bindings ∧ b.2.aid = id) :=
  k.bijectiveProof

/-- The certificate can also be indexed by rooted source paths, without using
upstream IDs or emitted row positions as typed path indices. -/
theorem Certificate.byPath (k : Certificate c o first u es) (path : Branch.PathRoot × CoreAdapter.Path)
    (h : path ∈ k.shape.occurrences.map (fun (root, site) => (root, site.path))) :
    ∃! b, b ∈ k.bindings ∧ typedPath b = path :=
  k.byPathProof path h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton
