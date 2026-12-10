module

public import Silmaril.Logic.Lem.Directives.Linker.Output.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
open Elaboration
variable {k root parent : Key} {x y : String} {d : Surface.DeclNode} {ds : List Surface.Decl}

private theorem names_origin (mem : (k, y) ∈ names parent d) :
    ∃ x, Spells d x y ∧ k = parent ++ [x] := by
  unfold names at mem
  split at mem
  · cases List.mem_singleton.mp mem
    exact ⟨_, .spec, rfl⟩
  · obtain ⟨m, hm, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨_, spelling, e⟩ := Option.map_eq_some_iff.mp eq
    cases e
    exact ⟨_, .method hm spelling, rfl⟩
  · simp at mem

private theorem block_origin (mem : (k, y) ∈ block root ds) :
    ∃ parent d x, Occurs d root ds parent ∧ Spells d x y ∧ k = parent ++ [x] := by
  fun_induction block root ds with
  | case1 => simp at mem
  | case2 _ _ _ _ _ ih rest =>
    rcases List.mem_append.mp mem with here | tail
    · obtain ⟨p, d, x, src, name, eq⟩ := ih here
      exact ⟨p, d, x,.nest src, name, eq⟩
    · obtain ⟨p, d, x, src, name, eq⟩ := rest tail
      exact ⟨p, d, x,.tail src, name, eq⟩
  | case3 _ _ _ _ ih =>
    rcases List.mem_append.mp mem with here | tail
    · obtain ⟨x, sp, eq⟩ := names_origin here
      exact ⟨_, _, x,.head, sp, eq⟩
    · obtain ⟨p, d, x, src, name, eq⟩ := ih tail
      exact ⟨p, d, x,.tail src, name, eq⟩

private theorem block_mem (src : Occurs d root ds parent) (sp : Spells d x y) :
    (parent ++ [x], y) ∈ block root ds := by
  induction src with
  | head =>
    cases sp with
    | spec => simp [block, names]
    | method m a =>
      simp only [block]
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by simp [a]⟩)
  | @tail _ e _ _ _ ih =>
    obtain ⟨_, d⟩ := e
    cases d <;> simp only [block] <;> exact List.mem_append_right _ ih
  | nest _ ih => rw [block]; exact List.mem_append_left _ ih

theorem spelling_iff {fs : List Surface.File} :
    (k, y) ∈ spellings fs ↔ ∃ parent d x, InSources fs parent d ∧ Spells d x y ∧ k = parent ++ [x] := by
  simp only [spellings, List.mem_flatMap, Option.mem_toList]
  constructor
  · rintro ⟨f, hf, m, hm, mem⟩
    obtain ⟨p, d, x, src, sp, eq⟩ := block_origin mem
    exact ⟨p, d, x, ⟨f, hf, m, hm, src⟩,sp, eq⟩
  · rintro ⟨p, d, x, ⟨f, hf, m, hm, src⟩,sp, rfl⟩
    exact ⟨f, hf, m, hm, block_mem src sp⟩

theorem signature_recorded {t fs js h} (rs : Records t fs js h) (src : InSources fs parent d)
    (sp : Spells d x y) : (⟨.function, parent ++ [x]⟩, .ascii y true) ∈ h := by
  induction rs with
  | base =>
    exact List.mem_map.mpr ⟨(_, _), spelling_iff.mpr ⟨_, _, _, src, sp, rfl⟩, rfl⟩
  | skip _ _ ih => exact ih
  | directive _ _ _ _ ih => exact .tail _ ih

end Silmaril.Logic.Lem.Directives.Linker.Output.Proofs
