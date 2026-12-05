module

public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate

open Silmaril.Cerberus
open Core Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec Bmc.PreexecCat
open Bmc.CoreVariadic Bmc.DirectScalarCandidate
open Bmc.CoreActionMetadata (Classifies Entry)

variable {M : MemoryModel} {σ a : Type}

private def StoresCovered (inputs : Bmc.CoreDirectData.InputKeys) (os : List (Occurrence M a)) (ds : Edges) : Prop :=
  ∀ o ∈ os, ∀ entry, Classifies (pathId o.1) o.2 entry → entry.form.kind = .store →
    ∃ edge ∈ ds, ∃ src ∈ os, StoreMotif inputs src o edge

private theorem StoresCovered.append {inputs : Bmc.CoreDirectData.InputKeys} {os ts : List (Occurrence M a)}
    {l r : Edges} (hl : StoresCovered inputs os l) (hr : StoresCovered inputs ts r) :
    StoresCovered inputs (os ++ ts) (l ++ r) := by
  intro o ho e hc hk
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨edge, he, src, hs, hm⟩ := hl o ho e hc hk
    exact ⟨edge, List.mem_append_left _ he, src, List.mem_append_left _ hs, hm⟩
  · obtain ⟨edge, he, src, hs, hm⟩ := hr o ho e hc hk
    exact ⟨edge, List.mem_append_right _ he, src, List.mem_append_right _ hs, hm⟩

private theorem load_not_store {p : Path} {x : E M a} {shape : IntegerBaseType × Sym}
    (h : Bmc.CoreDirectData.loadShape x = some shape) {o : Occurrence M a} (ho : o ∈ occurrences p x)
    {entry : Entry} (hc : Classifies (pathId o.1) o.2 entry) : entry.form.kind ≠ .store := by
  unfold Bmc.CoreDirectData.loadShape at h
  split at h
  · rw [occurrences] at ho
    have he := List.mem_singleton.mp ho
    subst o
    cases hc
    intro hk
    contradiction
  · contradiction

private theorem load_occurrence {p : Path} {x : E M a} {shape : IntegerBaseType × Sym}
    (h : Bmc.CoreDirectData.loadShape x = some shape) : ∃ o ∈ occurrences p x, o.1 = p := by
  unfold Bmc.CoreDirectData.loadShape at h
  split at h
  · rw [occurrences]
    exact ⟨_, List.mem_cons_self .., rfl⟩
  · contradiction

private theorem store_path {p : Path} {x : E M a} {shape : IntegerBaseType × Sym × Sym}
    (h : Bmc.CoreDirectData.storeShape x = some shape) {o : Occurrence M a} (ho : o ∈ occurrences p x) :
    o.1 = p := by
  unfold Bmc.CoreDirectData.storeShape at h
  split at h
  · rw [occurrences] at ho
    exact congrArg Prod.fst (List.mem_singleton.mp ho)
  · contradiction

private theorem closed_stores {inputs : Bmc.CoreDirectData.InputKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : Closed inputs p e ds) : StoresCovered inputs (occurrences p e) ds := by
  refine Closed.rec
    (motive_1 := fun p e ds _ => StoresCovered inputs (occurrences p e) ds)
    (motive_2 := fun p i xs ds _ => StoresCovered inputs (armOccurrences p i xs) ds)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro p ann pann o ho
    simp only [occurrences, List.not_mem_nil] at ho
  · intro p ann loc tag pol mo o ho entry hc hk
    rw [occurrences] at ho
    have he := List.mem_singleton.mp ho
    subst o
    cases hc
    contradiction
  · intro p ann pann ty x y l r mode _ _ hl hr
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, occurrences] <;> exact hl.append hr
  · intro p ann pann s x y mode hl
    have hp : StoresCovered inputs (occurrences (child p 0) x ++ occurrences (child p 1) y)
        [(pathId (child p 0), pathId (child p 1))] := by
      have sh := hl
      unfold Bmc.CoreDirectData.Link at sh
      split at sh
      next hx hy =>
        intro o ho entry hc hk
        rcases List.mem_append.mp ho with ho | ho
        · exact False.elim (load_not_store hx ho hc hk)
        · obtain ⟨src, hs, hsp⟩ := load_occurrence (p := child p 0) hx
          exact ⟨_, List.mem_cons_self .., src, List.mem_append_left _ hs,
            p, s, x, y, hl, hs, hsp, ho, store_path hy ho, rfl⟩
      next => contradiction
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, occurrences] <;> exact hp
  · intro p ann c t x y l r _ _ _ hl hr
    rw [occurrences]
    exact hl.append hr
  · intro p ann x ds _ h
    rw [occurrences]
    exact h
  · intro p ann xs ds _ _ h
    rw [occurrences]
    exact h
  · intro p i o ho
    rw [armOccurrences] at ho
    contradiction
  · intro p i x xs l r _ _ hl hr
    rw [armOccurrences]
    exact hl.append hr

theorem store_coverage {inputs : Bmc.CoreDirectData.InputKeys} {e : E M a} (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) (v : Vertex (g.metadata h).preexec)
    (hk : ((g.metadata h).entry v).form.kind = .store) :
    ∃ l, (l, v) ∈ (g.copyTable h).pairs ∧ ∃ o ∈ occurrences [] e,
      Classifies (pathId o.1) o.2 ((g.metadata h).entry v) ∧
      ∃ src ∈ occurrences [] e,
        StoreMotif inputs src o (actionId (g.metadata h).preexec l, actionId (g.metadata h).preexec v) := by
  let m := g.metadata h
  have hr : List.Forall₂ RowMatches (occurrences [] e) m.rows := (generate_direct_exact _ _ _ h).2.1.rows
  obtain ⟨hlen, hm⟩ := List.forall₂_iff_get.mp hr
  have hrows : m.rows.length = (ids m.preexec).length := by
    simpa [ids] using congrArg List.length m.aligned
  have hv : v.val < m.rows.length := hrows.symm ▸ v.isLt
  have ho : v.val < (occurrences [] e).length := hlen.symm ▸ hv
  let o := (occurrences [] e)[v.val]
  have hom : o ∈ occurrences [] e := List.getElem_mem ho
  have hmatch := hm v.val ho hv
  change RowMatches o m.rows[v.val] at hmatch
  obtain ⟨_, hid, hc⟩ := hmatch
  have hclass : Classifies (pathId o.1) o.2 (m.entry v) := by
    change some (pathId o.1) = some (m.entry v).id at hid
    exact Option.some.inj hid ▸ hc
  have hid' : actionId m.preexec v = pathId o.1 := by
    have hs := m.entry_signature v
    have hv' : v.val < (allActions m.preexec).length := by simpa [ids] using v.isLt
    rw [List.getElem?_eq_getElem (by simpa using hv'), List.getElem_map] at hs
    have he := congrArg Prod.fst (Option.some.inj hs)
    have hvid : actionId m.preexec v = (m.entry v).id := by
      simpa [actionId, ids, Entry.signature] using he.symm
    exact hvid.trans (Option.some.inj hid).symm
  obtain ⟨edge, he, src, hs, hc'⟩ := closed_stores (generate_direct_closed _ _ _ h).2 o hom _ hclass hk
  have he' : edge ∈ (g.copyTable h).pairs.map (fun (l, r) => (actionId m.preexec l, actionId m.preexec r)) :=
    (g.copyTable h).exactIds.symm ▸ he
  obtain ⟨⟨l, r⟩, hp, rfl⟩ := List.mem_map.mp he'
  obtain ⟨p, s, x, y, hl, hsl, hsp, hor, hop, hedge⟩ := hc'
  have hrv : actionId m.preexec r = actionId m.preexec v := by
    rw [hid', hop]
    exact congrArg Prod.snd hedge
  have hv' : r = v := by
    have hi (i : Vertex m.preexec) : (ids m.preexec).idxOf (actionId m.preexec i) = i.val :=
      congrArg Fin.val (actionIndex_actionId m.preexec g.property i)
    exact Fin.ext ((hi r).symm.trans ((congrArg (fun id => (ids m.preexec).idxOf id) hrv).trans (hi v)))
  subst r
  exact ⟨l, hp, o, hom, hclass, src, hs, p, s, x, y, hl, hsl, hsp, hor, hop, hedge⟩

end Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate
