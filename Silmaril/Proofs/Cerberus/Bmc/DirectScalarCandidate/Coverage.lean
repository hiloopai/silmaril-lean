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

private def StoresCovered (inputs : Bmc.CoreDirectData.InputKeys) (os : List (Occurrence M a))
    (ds : Edges) (sites : List (SeqSite M a)) : Prop :=
  ∀ o ∈ os, ∀ entry, Classifies (pathId o.1) o.2 entry → entry.form.kind = .store →
    ∃ edge ∈ ds, ∃ src ∈ os, NamedStoreMotif inputs sites src o edge

private theorem motif_mono {inputs : Bmc.CoreDirectData.InputKeys} {sites ss : List (SeqSite M a)}
    {src dst : Occurrence M a} {edge : ActionId × ActionId} (h : NamedStoreMotif inputs sites src dst edge)
    (hm : ∀ t ∈ sites, t ∈ ss) : NamedStoreMotif inputs ss src dst edge := by
  obtain ⟨p, ann, s, x, y, hp, ht⟩ := h
  exact ⟨p, ann, s, x, y, hm _ hp, ht⟩

private theorem StoresCovered.cons {inputs : Bmc.CoreDirectData.InputKeys} {os : List (Occurrence M a)}
    {ds : Edges} {sites : List (SeqSite M a)} (t : SeqSite M a) (h : StoresCovered inputs os ds sites) :
    StoresCovered inputs os ds (t :: sites) := by
  intro o ho entry hc hk
  obtain ⟨edge, hd, src, hs, hm⟩ := h o ho entry hc hk
  exact ⟨edge, hd, src, hs, motif_mono hm (fun _ ht => List.mem_cons_of_mem _ ht)⟩

private theorem StoresCovered.append {inputs : Bmc.CoreDirectData.InputKeys} {os ts : List (Occurrence M a)}
    {l r : Edges} {sl sr : List (SeqSite M a)} (hl : StoresCovered inputs os l sl)
    (hr : StoresCovered inputs ts r sr) : StoresCovered inputs (os ++ ts) (l ++ r) (sl ++ sr) := by
  intro o ho e hc hk
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨edge, he, src, hs, hm⟩ := hl o ho e hc hk
    exact ⟨edge, List.mem_append_left _ he, src, List.mem_append_left _ hs,
      motif_mono hm (fun _ h => List.mem_append_left _ h)⟩
  · obtain ⟨edge, he, src, hs, hm⟩ := hr o ho e hc hk
    exact ⟨edge, List.mem_append_right _ he, src, List.mem_append_right _ hs,
      motif_mono hm (fun _ h => List.mem_append_right _ h)⟩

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

private theorem closed_stores {inputs : Bmc.CoreDirectData.InputKeys} {bs : BoolKeys}
    {p : Path} {e : E M a} {ds : Edges}
    (h : ClosedAt inputs bs p e ds) : StoresCovered inputs (occurrences p e) ds (sequenceSites p e) := by
  refine ClosedAt.rec
    (motive_1 := fun _ p e ds _ => StoresCovered inputs (occurrences p e) ds (sequenceSites p e))
    (motive_2 := fun _ p i xs ds _ => StoresCovered inputs (armOccurrences p i xs) ds (armSequenceSites p i xs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ p ann pann o ho
    simp only [occurrences, List.not_mem_nil] at ho
  · intro _ p ann loc tag pol mo o ho entry hc hk
    rw [occurrences] at ho
    have he := List.mem_singleton.mp ho
    subst o
    cases hc
    contradiction
  · intro _ p ann pann ty x y l r mode _ _ hl hr
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, occurrences, sequenceSites] <;> exact (hl.append hr).cons _
  · intro _ p ann pann s x y mode hl _
    have hp : StoresCovered inputs (occurrences (child p 0) x ++ occurrences (child p 1) y)
        [(pathId (child p 0), pathId (child p 1))]
        ((p, .mk pann (.base (some s, .loaded .integer)), x, y) ::
          (sequenceSites (child p 0) x ++ sequenceSites (child p 1) y)) := by
      have sh := hl
      unfold Bmc.CoreDirectData.Link at sh
      split at sh
      next hx hy =>
        intro o ho entry hc hk
        rcases List.mem_append.mp ho with ho | ho
        · exact False.elim (load_not_store hx ho hc hk)
        · obtain ⟨src, hs, hsp⟩ := load_occurrence (p := child p 0) hx
          exact ⟨_, List.mem_cons_self .., src, List.mem_append_left _ hs,
            p, pann, s, x, y, List.mem_cons_self .., hl, hs, hsp, ho, store_path hy ho, rfl⟩
      next => contradiction
    cases mode <;> rw [Bmc.CoreDirectData.seqNode, occurrences, sequenceSites] <;> exact hp
  · intro _ p ann c x y l r _ _ _ hl hr
    rw [occurrences, sequenceSites]
    exact hl.append hr
  · intro _ p ann pann s rhs x ds _ _ _ h
    rw [occurrences, sequenceSites]
    exact h
  · intro _ p ann x ds _ h
    rw [occurrences, sequenceSites]
    exact h
  · intro _ p ann xs ds _ _ h
    rw [occurrences, sequenceSites]
    exact h
  · intro _ p i o ho
    rw [armOccurrences] at ho
    contradiction
  · intro _ p i x xs l r _ _ hl hr
    rw [armOccurrences, armSequenceSites]
    exact hl.append hr

theorem named_store_coverage {inputs : Bmc.CoreDirectData.InputKeys} {e : E M a} (g : DirectGenerated σ)
    (h : generateDirect inputs e = some g) (v : Vertex (g.metadata h).preexec)
    (hk : ((g.metadata h).entry v).form.kind = .store) :
    ∃ l, (l, v) ∈ (g.copyTable h).pairs ∧ ∃ o ∈ occurrences [] e,
      Classifies (pathId o.1) o.2 ((g.metadata h).entry v) ∧
      ∃ src ∈ occurrences [] e,
        NamedStoreMotif inputs (sequenceSites [] e) src o
          (actionId (g.metadata h).preexec l, actionId (g.metadata h).preexec v) := by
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
  obtain ⟨p, ann, s, x, y, hsit, hl, hsl, hsp, hor, hop, hedge⟩ := hc'
  have hrv : actionId m.preexec r = actionId m.preexec v := by
    rw [hid', hop]
    exact congrArg Prod.snd hedge
  have hv' : r = v := by
    have hi (i : Vertex m.preexec) : (ids m.preexec).idxOf (actionId m.preexec i) = i.val :=
      congrArg Fin.val (actionIndex_actionId m.preexec g.property i)
    exact Fin.ext ((hi r).symm.trans ((congrArg (fun id => (ids m.preexec).idxOf id) hrv).trans (hi v)))
  subst r
  exact ⟨l, hp, o, hom, hclass, src, hs, p, ann, s, x, y, hsit, hl, hsl, hsp, hor, hop, hedge⟩

end Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate
