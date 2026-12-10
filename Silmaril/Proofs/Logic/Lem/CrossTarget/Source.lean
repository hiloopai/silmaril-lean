module

public import Silmaril.Logic.Lem.CrossTarget.Source

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration

private theorem occurs {k path ds d} (h : Occurs d path ds k) :
    ∃ span, (k, ⟨span, d⟩) ∈ block path ds := by
  induction h with
  | @head path span ds => exact ⟨span, by rw [block.eq_def]; exact .head _⟩
  | tail _ ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, by rw [block.eq_def]; exact .tail _ (List.mem_append_right _ h)⟩
  | nest _ ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, by rw [block.eq_def]; exact .tail _ (List.mem_append_left _ h)⟩

private theorem origin {k path ds l d} (h : (k, ⟨l, d⟩) ∈ block path ds) :
    Occurs d path ds k := by
  match ds with
  | [] => simp [block] at h
  | head :: tail =>
    rw [block.eq_def, List.mem_cons, List.mem_append] at h
    rcases h with e | nest | rest
    · cases e; exact .head
    · split at nest
      · exact .nest (origin nest)
      · cases nest
    · exact .tail (origin rest)
termination_by sizeOf ds

public theorem sources {fs k d} :
    InSources fs k d ↔ ∃ span, (k, ⟨span, d⟩) ∈ declarations fs := by
  simp only [declarations, List.mem_flatMap, Option.mem_toList]
  constructor
  · rintro ⟨f, hf, n, hn, h⟩
    obtain ⟨l, hl⟩ := occurs h
    exact ⟨l, f, hf, n, hn, hl⟩
  · rintro ⟨l, f, hf, n, hn, hl⟩
    exact ⟨f, hf, n, hn, origin hl⟩

public theorem ordinary {fs k ts b x rhs}
    (src : InSources fs k (.value (.plain ts b))) (name : bindingRhs b = some (x, rhs)) :
    ∃ l, Site.mk (k ++ [x.val]) l .ordinary ts ∈ inventory fs := by
  obtain ⟨l, h⟩ := sources.mp src
  refine ⟨l, List.mem_flatMap.mpr ⟨_, h, ?_⟩⟩
  simp [sites, inactiveBindings, name, List.mem_eraseDups]

public theorem exclusive {manual specs ss} (a : Audit manual specs ss) (t : Surface.Target) :
    ((ss.filter fun s => decide (s.kind = .ordinary) && s.on t).map Site.key).Nodup := by
  have mem : t ∈ Directives.targets := by cases t <;> simp [Directives.targets]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ a.separate)
  intro x y hx hy sep eq
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have off := (sep eq (by simp [hx.2.1]) (.inl hy.2.1) t mem hx.2.2).2
  rw [hy.2.2] at off
  cases off

public theorem locked {manual specs ss} (a : Audit manual specs ss) (t : Surface.Target) :
    (ss.filter fun s => s.on t && (s.writes || decide (s.kind = .ordinary))).Pairwise
      (fun x y => x.writes → x.tagged → x.key ≠ y.key) := by
  have mem : t ∈ Directives.targets := by cases t <;> simp [Directives.targets]
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ a.separate)
  intro x y hx hy sep writes tagged eq
  simp only [List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx hy
  have notSpec : x.kind ≠ .spec := by intro spec; simp [Site.writes, spec] at writes
  have sameSlot : y.kind = .ordinary ∨ (x.writes ∧ x.tagged ∧ y.writes) :=
    hy.2.2.elim (fun w => Or.inr ⟨writes, tagged, w⟩) Or.inl
  have off := (sep eq notSpec sameSlot t mem hx.2.1).2
  rw [hy.2.1] at off
  cases off

end Silmaril.Logic.Lem.CrossTarget.Proofs
