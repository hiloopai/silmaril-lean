module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs
import Mathlib.Data.List.Nodup
import Silmaril.Cerberus.Bmc.PreexecCat.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Core Core.Dynamics Preexec PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission Binding)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

private theorem uniqueBinding {bs : List Binding} {f : Binding → Nat} {key : Nat}
    (h : key ∈ bs.map f) (unique : (bs.map f).Nodup) : ∃! b, b ∈ bs ∧ f b = key := by
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
  exact ⟨b,⟨hb,eq⟩,fun _ h' => List.inj_on_of_nodup_map unique h'.1 hb (h'.2.trans eq.symm)⟩

theorem bijectiveProof (k : Static g u es) :
    (∀ id ∈ u.rows.map Branch.SkeletonV1.Row.id, ∃! b, b ∈ k.bindings ∧ b.1.aid = id) ∧
    (∀ id ∈ ids (preexec a l tid), ∃! b, b ∈ k.bindings ∧ b.2.aid = id) := by
  constructor
  · intro id h
    exact uniqueBinding (k.upstreamDomain.mem_iff.mpr h) k.upstreamUnique
  · intro id h
    exact uniqueBinding (k.localDomain.symm ▸ h) k.localUnique

theorem upstreamIdTotalProof (k : Static g u es) (v : Vertex (preexec a l tid)) : (k.upstreamId v).isSome = true := by
  have h := actionId_mem (preexec a l tid) v
  rw [← k.localDomain] at h
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
  unfold Static.upstreamId
  apply List.lookup_isSome_iff.mpr
  refine ⟨(b.2.aid,b.1.aid),List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩,?_⟩
  simp [eq]

theorem observedProof {k : Static g u es} {m : Skeleton.Projected.Capture} {r : Skeleton.Enumerator.Capture}
    {c : Skeleton.CatSource.Capture} {d : Skeleton.Dependencies.Capture} {n : Nat}
    (s : Sample k m r c d n) (v : Vertex (preexec a l tid)) :
    ∃ id value, k.upstreamId v = some id ∧ expected g v = some value ∧ observed s.execution id = some value := by
  obtain ⟨hs,h⟩ := s.vertexAgreement v
  cases hv : expected g v with
  | none => simp [hv] at hs
  | some value =>
    cases hi : k.upstreamId v with
    | none => simp [Static.observedAt,hi,hv] at h
    | some id => exact ⟨id,value,rfl,rfl,by simpa [Static.observedAt,hi,hv] using h⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
