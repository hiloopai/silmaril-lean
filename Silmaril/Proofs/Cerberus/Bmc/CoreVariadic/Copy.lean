module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
public import Silmaril.Cerberus.Bmc.PreexecCat.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreVariadic.Correctness

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreVariadic

open Silmaril.Cerberus
open Core Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec Bmc.PreexecCat
open Silmaril.Cerberus.Bmc.CoreVariadic
open Bmc.CoreActionMetadata (Classifies Entry)

variable {M : MemoryModel} {σ a : Type}

private def EndpointIn (os : List (Occurrence M a)) (id : ActionId) (k : Bmc.BaseWitness.Kind) : Prop :=
  ∃ o ∈ os, pathId o.1 = id ∧ ∀ entry, Classifies id o.2 entry → entry.form.kind = k

private theorem EndpointIn.mono {os ts : List (Occurrence M a)} {id : ActionId} {k : Bmc.BaseWitness.Kind}
    (h : EndpointIn os id k) (hs : ∀ o ∈ os, o ∈ ts) : EndpointIn ts id k := by
  obtain ⟨o, ho, hi, hk⟩ := h
  exact ⟨o, hs o ho, hi, hk⟩

private theorem load_endpoint {p : Path} {x : E M a} {shape : IntegerBaseType × Sym}
    (h : Bmc.CoreDirectData.loadShape x = some shape) : EndpointIn (occurrences p x) (pathId p) .load := by
  unfold Bmc.CoreDirectData.loadShape at h
  split at h
  · rw [occurrences]
    refine ⟨_, List.mem_cons_self .., rfl, ?_⟩
    intro entry hc
    cases hc
    rfl
  · contradiction

private theorem store_endpoint {p : Path} {x : E M a} {shape : IntegerBaseType × Sym × Sym}
    (h : Bmc.CoreDirectData.storeShape x = some shape) : EndpointIn (occurrences p x) (pathId p) .store := by
  unfold Bmc.CoreDirectData.storeShape at h
  split at h
  · rw [occurrences]
    refine ⟨_, List.mem_cons_self .., rfl, ?_⟩
    intro entry hc
    cases hc
    rfl
  · contradiction

private def EndpointsIn (os : List (Occurrence M a)) (ds : Edges) : Prop :=
  ∀ pair ∈ ds, EndpointIn os pair.1 .load ∧ EndpointIn os pair.2 .store

private theorem EndpointsIn.append {os ts : List (Occurrence M a)} {l r : Edges}
    (hl : EndpointsIn os l) (hr : EndpointsIn ts r) : EndpointsIn (os ++ ts) (l ++ r) := by
  intro pair hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ⟨(hl _ hp).1.mono (fun _ h => List.mem_append_left _ h),
      (hl _ hp).2.mono (fun _ h => List.mem_append_left _ h)⟩
  · exact ⟨(hr _ hp).1.mono (fun _ h => List.mem_append_right _ h),
      (hr _ hp).2.mono (fun _ h => List.mem_append_right _ h)⟩

private theorem closed_endpoints {inputs : Bmc.CoreDirectData.InputKeys} {bs : BoolKeys}
    {p : Path} {e : E M a} {ds : Edges} (h : ClosedAt inputs bs p e ds) : EndpointsIn (occurrences p e) ds := by
  refine ClosedAt.rec
    (motive_1 := fun _ p e ds _ => EndpointsIn (occurrences p e) ds)
    (motive_2 := fun _ p i xs ds _ => EndpointsIn (armOccurrences p i xs) ds)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun _ hm => nomatch hm
  · exact fun _ hm => nomatch hm
  · intro _ p ann pann ty x y l r mode _ _ hl hr
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, occurrences] <;> exact hl.append hr
  · intro _ p ann pann s x y mode hl _
    unfold Bmc.CoreDirectData.Link at hl
    split at hl
    next hx hy =>
      have hm : EndpointsIn (occurrences (child p 0) x ++ occurrences (child p 1) y)
          [(pathId (child p 0), pathId (child p 1))] := by
        intro pair hp
        have he := List.mem_singleton.mp hp
        subst pair
        exact ⟨(load_endpoint hx).mono (fun _ h => List.mem_append_left _ h),
          (store_endpoint hy).mono (fun _ h => List.mem_append_right _ h)⟩
      cases mode <;> rw [Bmc.CoreDirectData.seqNode, occurrences] <;> exact hm
    next => contradiction
  · intro _ p ann c x y l r _ _ _ hl hr
    rw [occurrences]
    exact hl.append hr
  · intro _ p ann pann s rhs x ds _ _ _ h
    rw [occurrences]
    exact h
  · intro _ p ann x ds _ h
    rw [occurrences]
    exact h
  · intro _ p ann xs ds _ _ h
    rw [occurrences]
    exact h
  · exact fun _ hm => nomatch hm
  · intro _ p i x xs l r _ _ hl hr
    rw [armOccurrences]
    exact hl.append hr

private theorem endpoint_vertex (m : Bmc.CoreActionMetadata.Generated σ) {os : List (Occurrence M a)}
    (hr : List.Forall₂ RowMatches os m.rows) {id : ActionId} {k : Bmc.BaseWitness.Kind}
    (h : EndpointIn os id k) : ∃ v : Vertex m.preexec, actionId m.preexec v = id ∧ (m.entry v).form.kind = k := by
  obtain ⟨o, ho, hi, hk⟩ := h
  obtain ⟨i, hio, he⟩ := List.mem_iff_getElem.mp ho
  obtain ⟨hlen, ha⟩ := List.forall₂_iff_get.mp hr
  have hir : i < m.rows.length := hlen ▸ hio
  have hlen' : m.rows.length = (ids m.preexec).length := by
    simpa [ids] using congrArg List.length m.aligned
  let v : Vertex m.preexec := ⟨i, hlen' ▸ hir⟩
  have hm := ha i hio hir
  change RowMatches os[i] m.rows[i] at hm
  rw [he] at hm
  obtain ⟨_, hid, hc⟩ := hm
  have he' : m.entry v = m.rows[i].2 := rfl
  have hid' : id = (m.entry v).id := Option.some.inj (by simpa only [Function.comp_apply, hi, he'] using hid)
  refine ⟨v, ?_, hk _ (hid' ▸ (he'.symm ▸ hc))⟩
  have hs := m.entry_signature v
  have hv : v.val < (allActions m.preexec).length := by simpa [ids] using v.isLt
  rw [List.getElem?_eq_getElem (by simpa using hv), List.getElem_map] at hs
  have hh := congrArg Prod.fst (Option.some.inj hs)
  simpa [actionId, ids, Entry.signature, ← hid'] using hh.symm

private theorem finite_endpoint (p : Preexecution σ) (hu : idsUnique p) (id : ActionId)
    (q : Vertex p → Prop) (h : ∃ v, actionId p v = id ∧ q v) :
    ∃ hm : id ∈ ids p, q (actionIndex p id hm) := by
  obtain ⟨v, rfl, hv⟩ := h
  exact ⟨actionId_mem p v, by rwa [actionIndex_actionId p hu v]⟩

theorem copy_ends (m : Bmc.CoreActionMetadata.Generated σ) (hu : idsUnique m.preexec)
    {inputs : Bmc.CoreDirectData.InputKeys} {e : E M a} {ds : Edges}
    (h : Closed inputs [] e ds) (hr : List.Forall₂ RowMatches (occurrences [] e) m.rows) :
    ∀ edge ∈ ds, CopyEnds m edge := by
  intro edge he
  obtain ⟨hl, hs⟩ := closed_endpoints h edge he
  obtain ⟨hlm, hlk⟩ := finite_endpoint m.preexec hu edge.1 _ (endpoint_vertex m hr hl)
  obtain ⟨hsm, hsk⟩ := finite_endpoint m.preexec hu edge.2 _ (endpoint_vertex m hr hs)
  exact ⟨hlm, hsm, hlk, hsk⟩

theorem copy_index_ids (m : Bmc.CoreActionMetadata.Generated σ) (raw : Edges)
    (h : ∀ pair ∈ raw, CopyEnds m pair) :
    (copyIndex m raw h).map (fun (l, r) => (actionId m.preexec l, actionId m.preexec r)) = raw := by
  rw [copyIndex, List.map_map]
  calc
    _ = raw.attach.map Subtype.val := by
      apply List.map_congr_left
      intro x _
      simp [actionId_actionIndex]
    _ = raw := List.attach_map_subtype_val raw

theorem copy_index_kinds (m : Bmc.CoreActionMetadata.Generated σ) (raw : Edges)
    (h : ∀ pair ∈ raw, CopyEnds m pair) (x : Vertex m.preexec × Vertex m.preexec)
    (hx : x ∈ copyIndex m raw h) : (m.entry x.1).form.kind = .load ∧ (m.entry x.2).form.kind = .store := by
  obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨(h edge.val edge.property).loadKind, (h edge.val edge.property).storeKind⟩

theorem direct_aligned (g : DirectGenerated σ) {e : E M a} (h : Exact [] e g.val.body) :
    signatures g.val.body.rows = (allActions g.val.preexec).map signature := by
  rw [DirectResult.preexec, (source_carrier _ _).2, h.aligned]

theorem check_copies_iff {n : Nat} (values : ScalarValues n) (active : Fin n → Bool) (pairs : List (Fin n × Fin n)) :
    values.checkCopies active pairs = true ↔ values.Copies active pairs := by
  simp only [ScalarValues.checkCopies, ScalarValues.Copies, List.all_eq_true]
  apply forall_congr'
  intro pair
  apply forall_congr'
  intro _
  cases h : active pair.2 <;> cases hl : values.readResult pair.1 <;> cases hr : values.storePayload pair.2 <;>
    simp [ScalarValues.checkCopy, h, hl, hr]
  exact fun _ => ⟨Eq.symm, Eq.symm⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreVariadic
