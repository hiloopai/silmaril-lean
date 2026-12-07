module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.EventProjection.Defs
import Mathlib.Data.List.Nodup
import Silmaril.Cerberus.Bmc.PreexecCat.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.EventProjection

open Core Core.Dynamics Preexec PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission Binding idMap)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

private theorem lookupMember {bs : List (Nat × Nat)} (nd : (bs.map Prod.fst).Nodup)
    {a b : Nat} (mem : (a,b) ∈ bs) : bs.lookup a = some b := by
  have hs : (bs.lookup a).isSome = true := List.lookup_isSome_iff.mpr ⟨(a,b), mem, by simp⟩
  cases h : bs.lookup a with
  | none => simp [h] at hs
  | some v =>
    obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp h
    have found : (a,v) ∈ bs := by rw [eq]; simp
    have same := List.inj_on_of_nodup_map nd found mem rfl
    exact congrArg (fun p => some p.2) same

theorem installedRange {t : TypedBranch.Capture} {o : Observations} {first : Nat}
    {k : Skeleton.Certificate t o first u es} {d : Skeleton.Dependencies.Capture}
    {guard : GuardBinding.Capture} {s : Skeleton.Dependencies.StaticActivity k d guard}
    {m : Skeleton.MemoryAssertions.Capture} {c : Skeleton.ExactRf.Capture}
    (rf : Skeleton.ExactRf.Linked s m c) :
    (c.ast.rows.map Skeleton.MemoryAssertions.Row.aid).Perm (List.range Branch.Rows) := by
  have h := rf.checked
  simp only [Skeleton.ExactRf.check, Skeleton.ExactRf.checkTrees, Bool.and_eq_true] at h
  have hi : Skeleton.ExactRf.inventory c = true := by tauto
  simp only [Skeleton.ExactRf.inventory, Bool.and_eq_true] at hi
  apply List.isPerm_iff.mp
  change (c.ast.rows.map Skeleton.MemoryAssertions.Row.aid).isPerm [0,1,2,3,4,5] = true
  tauto

theorem hit (st : Static g u es) (h : st.eventIds.Perm (List.range Branch.Rows))
    (i : Fin Branch.Rows) : st.eventOfVertex h (st.vertexOfEvent h i) = i :=
  Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem (h.mem_iff.mpr (List.mem_range.mpr i.isLt))))

theorem roundTrip (st : Static g u es) (h : st.eventIds.Perm (List.range Branch.Rows))
    (v : Vertex (preexec a l tid)) : st.vertexOfEvent h (st.eventOfVertex h v) = v :=
  Fin.ext (st.upstreamUnique.eq_of_getElem_eq _ _ (congrArg Fin.val (hit st h (st.eventOfVertex h v))))

theorem agrees (st : Static g u es) (h : st.eventIds.Perm (List.range Branch.Rows))
    (v : Vertex (preexec a l tid)) : st.upstreamId v = some (st.eventOfVertex h v).val := by
  have lenB : st.bindings.length = (ids (preexec a l tid)).length := by
    simpa [Static.eventIds] using st.eventIds_length
  let b := st.bindings[v.val]'(lenB.symm ▸ v.isLt)
  have hb : b ∈ st.bindings := List.getElem_mem _
  have hid : actionId (preexec a l tid) v = b.2.aid := by
    unfold actionId
    simp only [← st.localDomain, List.getElem_map]
    rfl
  have hval : (st.eventOfVertex h v).val = b.1.aid := by
    simp only [Static.eventOfVertex, Static.eventIds, List.getElem_map]
    rfl
  have nd : (((idMap st.bindings).map Prod.swap).map Prod.fst).Nodup := by
    simpa [idMap, List.map_map, Function.comp_def] using st.localUnique
  rw [Static.upstreamId, hid, hval]
  exact lookupMember nd (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl⟩)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.EventProjection
