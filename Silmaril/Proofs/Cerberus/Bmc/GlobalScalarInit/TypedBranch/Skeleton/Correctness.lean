module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Defs
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton

variable {c : Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}

private theorem uniqueBinding {α : Type} {bs : List Binding} {f : Binding → α} {key : α}
    (h : key ∈ bs.map f) (unique : (bs.map f).Nodup) :
    ∃! b, b ∈ bs ∧ f b = key := by
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
  exact ⟨b, ⟨hb, eq⟩, fun _ h' => List.inj_on_of_nodup_map unique h'.1 hb (h'.2.trans eq.symm)⟩

theorem Certificate.bijectiveProof (k : Certificate c o first u es) :
    (∀ id ∈ u.rows.map Branch.SkeletonV1.Row.id, ∃! b, b ∈ k.bindings ∧ b.1.aid = id) ∧
    (∀ id ∈ Branch.carrier k.shape.global k.shape.body, ∃! b, b ∈ k.bindings ∧ b.2.aid = id) := by
  constructor
  · intro id h
    exact uniqueBinding (k.proved.upstreamDomain.mem_iff.mpr h) k.proved.upstreamIds
  · intro id h
    exact uniqueBinding (k.proved.typedDomain.symm ▸ h) k.proved.typedIds

theorem Certificate.byPathProof (k : Certificate c o first u es) (path : Branch.PathRoot × CoreAdapter.Path)
    (h : path ∈ k.shape.occurrences.map (fun (root, site) => (root, site.path))) :
    ∃! b, b ∈ k.bindings ∧ typedPath b = path :=
  uniqueBinding (k.proved.typedPaths.symm ▸ h) k.proved.uniquePaths

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton
