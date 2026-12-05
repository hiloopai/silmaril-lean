module

public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
public import Silmaril.Cerberus.Bmc.ScopedBody.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreOccurrenceIds

open Silmaril.Cerberus
open Core Bmc.CoreAdapter Bmc.CoreOccurrenceIds Bmc.Preexec Bmc.PreexecCat

private theorem cons_code {i id : Nat} {p : Path} (h : idOf (i :: p) = some id) :
    i < 2 ∧ ∃ n : Nat, idOf p = some n ∧ 2 * n + i = id := by
  by_cases hi : i < 2
  · exact ⟨hi, by simpa only [idOf, ite_eq_left hi, Option.map_eq_some_iff] using h⟩
  · simp [idOf, hi] at h

private theorem nil_code {id : Nat} (h : idOf [] = some id) : id = 1 :=
  (Option.some.inj h).symm

private theorem id_pos {p : Path} {id : Nat} (h : idOf p = some id) : 0 < id := by
  induction p generalizing id with
  | nil => rw [nil_code h]; decide
  | cons i p ih =>
    obtain ⟨_, n, hn, rfl⟩ := cons_code h
    have := ih hn
    omega

theorem idOf_injective (p q : Path) (id : Nat) (hp : idOf p = some id) (hq : idOf q = some id) :
    p = q := by
  induction p generalizing q id with
  | nil =>
    cases q with
    | nil => rfl
    | cons j q =>
      obtain ⟨_, n, hn, he⟩ := cons_code hq
      have := id_pos hn
      have := nil_code hp
      omega
  | cons i p ih =>
    obtain ⟨hi, n, hn, he⟩ := cons_code hp
    cases q with
    | nil =>
      have := id_pos hn
      have := nil_code hq
      omega
    | cons j q =>
      obtain ⟨hj, m, hm, he'⟩ := cons_code hq
      have hij : i = j := by omega
      have hnm : n = m := by omega
      exact congrArg₂ List.cons hij (ih q n hn (hnm.symm ▸ hm))

theorem idOf_exists (p : Path) : (∃ id, idOf p = some id) ↔ ∀ i ∈ p, i < 2 := by
  induction p with
  | nil => simp [idOf]
  | cons i p ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨id, hid⟩
      obtain ⟨hi, n, hn, _⟩ := cons_code hid
      exact ⟨hi, ih.mp ⟨n, hn⟩⟩
    · rintro ⟨hi, hp⟩
      obtain ⟨n, hn⟩ := ih.mpr hp
      exact ⟨2 * n + i, by simp [idOf, hi, hn]⟩

private theorem child_suffix {p : Path} {q : Path} {i : Nat} (hi : i < 2)
    (h : ∃ s, q = child p i ++ s ∧ ∀ j ∈ s, j < 2) :
    ∃ s, q = p ++ s ∧ ∀ j ∈ s, j < 2 := by
  obtain ⟨s, he, hs⟩ := h
  exact ⟨i :: s, by simpa [child, List.append_assoc] using he, List.forall_mem_cons.mpr ⟨hi, hs⟩⟩

private theorem occurrence_suffix {M : MemoryModel} {a bty sym : Type}
    (p : Path) (e : Expr M a bty sym) :
    ∀ o ∈ Bmc.CoreActionMetadata.occurrences p e, ∃ s, o.1 = p ++ s ∧ ∀ i ∈ s, i < 2 := by
  induction p, e using Bmc.CoreActionMetadata.occurrences.induct with
  | case1 p ann act =>
    intro o ho
    simp [Bmc.CoreActionMetadata.occurrences] at ho
    subst o
    exact ⟨[], by simp, by simp⟩
  | case2 p ann pe l r il ir | case3 p ann pe l r il ir | case4 p ann pe l r il ir =>
    intro o ho
    simp only [Bmc.CoreActionMetadata.occurrences, List.mem_append] at ho
    exact ho.elim (fun h => child_suffix (by decide : 0 < 2) (il o h))
      (fun h => child_suffix (by decide : 1 < 2) (ir o h))
  | case5 p ann l r il ir =>
    intro o ho
    simp only [Bmc.CoreActionMetadata.occurrences, List.mem_append] at ho
    exact ho.elim (fun h => child_suffix (by decide : 0 < 2) (il o h))
      (fun h => child_suffix (by decide : 1 < 2) (ir o h))
  | case6 p ann pat pe b ih =>
    intro o ho
    exact child_suffix (by decide : 0 < 2) (ih o (by simpa [Bmc.CoreActionMetadata.occurrences] using ho))
  | case7 p ann b ih =>
    intro o ho
    exact child_suffix (by decide : 0 < 2) (ih o (by simpa [Bmc.CoreActionMetadata.occurrences] using ho))
  | case8 p e =>
    intro o ho
    unfold Bmc.CoreActionMetadata.occurrences at ho
    split at ho <;> first | contradiction | solve_by_elim

theorem occurrence_has_id {M : MemoryModel} {a bty sym : Type} (e : Expr M a bty sym)
    (o : Path × PolarizedAction M a bty sym) (h : o ∈ Bmc.CoreActionMetadata.occurrences [] e) :
    ∃ id, idOf o.1 = some id := by
  obtain ⟨s, he, hs⟩ := occurrence_suffix [] e o h
  exact (idOf_exists o.1).mpr (by simpa only [he, List.nil_append] using hs)

private theorem join_nodup {M : MemoryModel} {a bty sym : Type} (p : Path) (l r : Expr M a bty sym)
    (hl : ((Bmc.CoreActionMetadata.occurrences (child p 0) l).map Prod.fst).Nodup)
    (hr : ((Bmc.CoreActionMetadata.occurrences (child p 1) r).map Prod.fst).Nodup) :
    (((Bmc.CoreActionMetadata.occurrences (child p 0) l) ++
      (Bmc.CoreActionMetadata.occurrences (child p 1) r)).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hl, hr, ?_⟩
  intro x hx y hy hxy
  obtain ⟨ol, hml, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ow, hmr, rfl⟩ := List.mem_map.mp hy
  obtain ⟨sl, hpl, _⟩ := occurrence_suffix (child p 0) l ol hml
  obtain ⟨sr, hpr, _⟩ := occurrence_suffix (child p 1) r ow hmr
  rw [hpl, hpr] at hxy
  simp [child, List.append_assoc] at hxy

theorem occurrence_paths_nodup {M : MemoryModel} {a bty sym : Type} (p : Path) (e : Expr M a bty sym) :
    ((Bmc.CoreActionMetadata.occurrences p e).map Prod.fst).Nodup := by
  induction p, e using Bmc.CoreActionMetadata.occurrences.induct with
  | case1 => simp [Bmc.CoreActionMetadata.occurrences]
  | case2 p ann pe l r il ir | case3 p ann pe l r il ir | case4 p ann pe l r il ir =>
    simpa only [Bmc.CoreActionMetadata.occurrences] using join_nodup p l r il ir
  | case5 p ann l r il ir =>
    simpa only [Bmc.CoreActionMetadata.occurrences] using join_nodup p l r il ir
  | case6 p ann pat pe b ih | case7 p ann b ih =>
    simpa only [Bmc.CoreActionMetadata.occurrences] using ih
  | case8 =>
    unfold Bmc.CoreActionMetadata.occurrences
    split <;> solve_by_elim

theorem generate_exact {M : MemoryModel} {a σ : Type} (ρ : Bmc.CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (out : Bmc.CoreActionMetadata.Generated σ)
    (h : Bmc.CoreOccurrenceIds.generate ρ e deps = some out) :
    idsUnique out.preexec ∧
      List.Forall₂ (Bmc.CoreActionMetadata.RowMatches idOf) (Bmc.CoreActionMetadata.occurrences [] e) out.rows := by
  obtain ⟨hs, hr⟩ := Bmc.CoreActionMetadata.generate_exact ρ idOf e deps out h
  obtain ⟨_, b, _, _, hg⟩ := Bmc.ScopedBody.lowerPreexec_sound _ _ _ _ _ hs
  exact ⟨((Bmc.CorePreexec.generate_eq_some b deps out.preexec).mp hg).2, hr⟩

theorem vertex_source {M : MemoryModel} {a σ : Type} (ρ : Bmc.CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (out : Bmc.CoreActionMetadata.Generated σ)
    (h : Bmc.CoreOccurrenceIds.generate ρ e deps = some out) (v : Vertex out.preexec) :
    ∃ occ, (Bmc.CoreActionMetadata.occurrences [] e)[v.val]? = some occ ∧
      idOf occ.1 = some (out.entry v).id ∧ Bmc.CoreActionMetadata.Classifies (out.entry v).id occ.2 (out.entry v) := by
  obtain ⟨_, hr⟩ := generate_exact ρ e deps out h
  have hlen : out.rows.length = (ids out.preexec).length := by
    simpa [ids] using congrArg List.length out.aligned
  have hv : v.val < out.rows.length := hlen.symm ▸ v.isLt
  have ho := hr.length_eq.symm ▸ hv
  have hb := hr.get ho hv
  exact ⟨_, List.getElem?_eq_getElem ho, hb.2⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreOccurrenceIds
