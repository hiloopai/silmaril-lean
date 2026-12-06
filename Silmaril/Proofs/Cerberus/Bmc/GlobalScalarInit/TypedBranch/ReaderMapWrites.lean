module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites

open CoreAdapter
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order (Tree)
open Preexec.ActionMap.Writes (Entry Read roles install install_mem install_outside run_roles)

private theorem taggedFirst (tid : Int) (t : Tree) :
    (first tid t).map Entry.role = t.plan.ids.map (⟨·,tid⟩) := by
  induction t <;> simp [first, Tree.plan, *]

private theorem firstIds (tid : Int) (t : Tree) : (first tid t).map (fun a => a.role.id) = t.plan.ids := by
  induction t <;> simp [first, Tree.plan, *]

private theorem childLists (t : Tree) (r : Read) (h : r ∈ reads t) :
    ∃ ls rs, (r.leftUid, ls) ∈ t.plan.reads ∧ (r.rightUid, rs) ∈ t.plan.reads ∧
      ls ++ rs ⊆ t.plan.ids := by
  induction t with
  | silent | leaf => simp [reads] at h
  | join l r il ir =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,b,ha,hb,sub⟩ := il h
      exact ⟨a,b,List.mem_append_left _ ha,List.mem_append_left _ hb,fun _ hm => List.mem_append_left _ (sub hm)⟩
    · obtain ⟨a,b,ha,hb,sub⟩ := ir h
      exact ⟨a,b,List.mem_append_right _ ha,List.mem_append_right _ hb,fun _ hm => List.mem_append_right _ (sub hm)⟩
  | seq mode lu ru l rr il ir =>
    simp only [reads, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · obtain ⟨a,b,ha,hb,sub⟩ := il h
      exact ⟨a,b,by simp [Tree.plan,ha],by simp [Tree.plan,hb],fun _ hm => List.mem_append_left _ (sub hm)⟩
    · obtain ⟨a,b,ha,hb,sub⟩ := ir h
      exact ⟨a,b,by simp [Tree.plan,ha],by simp [Tree.plan,hb],fun _ hm => List.mem_append_right _ (sub hm)⟩
    · exact ⟨l.plan.ids,rr.plan.ids,by simp [Tree.plan],by simp [Tree.plan],fun _ hm => hm⟩

theorem firstBindingProof (tid : Int) (base : Preexec.ActionMap.Writes.Map) (t : Tree)
    (nd : t.plan.ids.Nodup) (i : Nat) (hi : i ∈ t.plan.ids) :
    roles (install base (first tid t)) i = some ⟨i,tid⟩ := by
  have tagMem : (⟨i,tid⟩ : Preexec.ActionMap.Row) ∈ (first tid t).map Entry.role := by
    rw [taggedFirst]; exact List.mem_map_of_mem hi
  obtain ⟨a,ha,he⟩ := List.mem_map.mp tagMem
  have h := install_mem base (first tid t) a ha (by rwa [firstIds])
  simpa only [he] using h

private theorem treeReplay (tid : Int) (cache : Order.Cache) (base : Preexec.ActionMap.Writes.Map) (t : Tree)
    (ht : t.replay cache = some t.plan) :
    ∃ m, replay tid cache base t = some m ∧
      (∀ id ∈ t.plan.ids, roles m id = some ⟨id,tid⟩) ∧
      ∀ id ∉ t.plan.ids, roles m id = roles base id := by
  obtain ⟨_,nd,look⟩ := (t.replay_iff cache t.plan).mp ht
  let installed := install base (first tid t)
  have entry : ∀ i ∈ t.plan.ids, roles installed i = some ⟨i,tid⟩ := firstBindingProof tid base t nd
  obtain ⟨m,hm,same⟩ := run_roles cache installed (reads t) (by
    intro r h
    obtain ⟨ls,rs,hl,hr,sub⟩ := childLists t r h
    exact ⟨ls,rs,look _ hl,look _ hr,fun i hi => ⟨⟨i,tid⟩,entry i (sub hi),rfl⟩⟩)
  refine ⟨m,by simpa [replay,nd,installed] using hm, by rwa [same],?_⟩
  intro i hi
  rw [same]
  exact install_outside base (first tid t) i (by rwa [firstIds])

theorem readerBindingsProof (s : Scope) (n : Nat) (p : Path) (body : Body) (e : Eval) (t : Tree)
    (cache : ActionCache.Table) (tid : Int) (base : Preexec.ActionMap.Writes.Map)
    (he : eval s n p body = some e) (ht : Order.resolve s n p body = some t)
    (hc : ActionCache.derive s n p body = some cache) (nd : t.plan.ids.Nodup) :
    ∃ m, replay tid cache.cache base t = some m ∧
      (∀ id ∈ e.actions.map Prod.fst, roles m id = some ⟨id,tid⟩) ∧
      ∀ id ∉ e.actions.map Prod.fst, roles m id = roles base id := by
  obtain ⟨ids,h⟩ := ActionCache.replay_derived s n p body e t cache he ht hc nd
  rw [ids]
  exact treeReplay tid cache.cache base t h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites
