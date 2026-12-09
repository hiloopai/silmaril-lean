module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.Thms
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics CoreAdapter Preexec WitnessSmt RankedReplay Producer Continuation
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

private def scopedTid (id : Nat) : Int := if id = 0 then -1 else 0

private theorem sourceInit (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) :
    (source a l tid).initialThread = tid+1 := rfl

private theorem sourceTid (a : Ranked.Projection q slot) (l : LocationInput p) (tid id : Nat) :
    (source a l tid).threadOf id = if id = 0 then tid+1 else tid := by
  by_cases h0 : id = 0 <;> by_cases h1 : id = 1 <;>
    simp [source,Projected.source,LocationInput.named,Projected.aid,h0,h1] at *

private theorem rawEndpoints {n : Nat} (o : Scoped.Result p n q.source)
    (rawEq : o.raw = readerInput [⟨0,-1⟩,⟨1,0⟩] [(0,1)] o.reader 0 o.taint.deps)
    {x y : Nat} (h : (x,y) ∈ o.raw.prod) : x ∈ 0 :: 1 :: o.reader.ids ∧ y ∈ 0 :: 1 :: o.reader.ids := by
  have cart (xs ys : List Nat) : (x,y) ∈ cartesian xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [cartesian]
  rw [rawEq] at h
  change (x,y) ∈ cartesian [0,1] o.reader.ids ++ [(0,1)] ++ o.reader.po at h
  have cases : (x ∈ [0,1] ∧ y ∈ o.reader.ids) ∨ (x,y) = (0,1) ∨ (x,y) ∈ o.reader.po := by
    simpa only [List.append_assoc,List.mem_append,cart,List.mem_singleton] using h
  rcases cases with h | h | h
  · exact ⟨List.mem_append_left _ h.1,by simp [h.2]⟩
  · cases h
    simp
  · have endpoints := o.tree.plan_endpoints (o.readerPo ▸ h)
    rw [← o.readerIds] at endpoints
    simp [endpoints.1,endpoints.2]

private theorem sameThread (a : Ranked.Projection q slot) (l : LocationInput p) (tid x y : Nat) :
    (scopedTid x == scopedTid y) = ((source a l tid).threadOf x == (source a l tid).threadOf y) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,sourceTid,scopedTid]

private theorem initialTest (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat)
    {n : Nat} (o : Scoped.Result p n q.source)
    (rawEq : o.raw = readerInput [⟨0,-1⟩,⟨1,0⟩] [(0,1)] o.reader 0 o.taint.deps)
    (fresh : 0 ∉ o.reader.ids) (r : ActionMap.Row) (hr : r ∈ o.raw.actions) :
    (r.tid == -1) = ((source a l tid).threadOf r.id == (source a l tid).initialThread) := by
  simp only [rawEq,readerInput,List.cons_append,List.nil_append,List.mem_cons,List.mem_map] at hr
  rcases hr with rfl | rfl | ⟨x,hx,rfl⟩
  · simp [sourceTid,sourceInit]
  · simp [sourceTid,sourceInit]
  · have h : x ≠ 0 := fun e => fresh (e ▸ hx)
    simp [sourceTid,sourceInit,h]

theorem projectedAlignmentProof (g : Checked a l tid) (u : Inputs) (unique : UniqueUIDs a u) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : Cut a o.scope n) :
    o.projected.initial.map ActionMap.Row.id = [0] ∧
    o.projected.ordinary.map ActionMap.Row.id = (preexec a l tid).actions.map Action.id ∧
    o.projected.po = (preexec a l tid).po ∧
    (∀ x y, (x,y) ∈ o.projected.po → 1 ≤ x ∧ 2 ≤ y) := by
  obtain ⟨ordered,rawOrder⟩ := run_alignment g u unique n o h cut
  simp only [run,Scoped.buildFromRead,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,build⟩ := h
  rw [Scoped.build,Option.map_eq_some_iff] at build
  obtain ⟨⟨result,origin⟩,_,eq⟩ := build
  dsimp only at eq
  subst result
  obtain ⟨i,j,hi,hj,di,dj,rawEq⟩ := origin.rawInput
  have looked := initializer_lookup a
  change occurrenceId a .initializer (Stage.path .create) = some i at hi
  change occurrenceId a .initializer (Stage.path .store) = some j at hj
  have e₁ := Option.some.inj (hi.symm.trans looked.1)
  have e₂ := Option.some.inj (hj.symm.trans looked.2)
  subst i; subst j
  obtain ⟨cRole,sRole,rRole⟩ := origin.finalRoles hi hj
  have role : ∀ id ∈ 0 :: 1 :: o.reader.ids,
      ActionMap.Writes.roles o.finalMap id = some ⟨id,scopedTid id⟩ := by
    intro id hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hm
    · exact cRole
    · exact sRole
    · have hn : id ≠ 0 := fun h => di (h ▸ hm)
      simpa [scopedTid,hn] using rRole id hm
  have supply : o.raw.actions.map ActionMap.Row.id = (source a l tid).actions.map Action.id := by
    rw [rawEq,source_supply a l tid]
    simp [readerInput,Output.ids,ordered,List.map_map,Function.comp_def]
  obtain ⟨part₀,part₁,po⟩ := ActionMap.project_source_partition_order _ _ _ _ _ _ _ _ o.projectedBy
    supply rawOrder scopedTid (fun x y he => let h := rawEndpoints o rawEq he; ⟨role _ h.1,role _ h.2⟩)
    (initialTest a l tid o rawEq di) (fun x y _ => sameThread a l tid x y)
  refine ⟨part₀.trans g.inventory.initial_eq,part₁,po,?_⟩
  intro x y edge
  rw [po] at edge
  change (x,y) ∈ (preexec a l tid).po at edge
  exact g.inventory.poEndpoints (by simpa [rawB] using edge)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
