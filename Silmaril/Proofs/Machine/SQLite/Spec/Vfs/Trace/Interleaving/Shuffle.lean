module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Defs
public import Silmaril.Semantics.Brookes.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Basic

/-! # Proofs: two-name interleavings are Brookes shuffles -/

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Interleaving
open Silmaril.Semantics.Brookes (Shuffle)

theorem map_strip_map_tag {N : Type} (n : N) (l : Local) : (l.map (tag n)).map strip = l := by
  simp [Function.comp_def, strip_tag]

theorem project_of_shuffle {xs ys zs : Trace Bool} (h : Shuffle xs ys zs)
    (hx : ∀ e ∈ xs, e.vfsName = true) (hy : ∀ e ∈ ys, e.vfsName = false) :
    project true zs = xs.map strip ∧ project false zs = ys.map strip := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | left e _ ih =>
    have he := hx e List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)) hy
    simp [project_cons, he, h₁, h₂]
  | right e _ ih =>
    have he := hy e List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih hx (fun a ha => hy a (List.mem_cons_of_mem _ ha))
    simp [project_cons, he, h₁, h₂]

theorem mem_interleavings_bool_iff_shuffle (t : Trace Bool) (b : Bundle Bool) :
    t ∈ interleavings b ↔
      Shuffle ((b true).map (tag true)) ((b false).map (tag false)) t := by
  constructor
  · intro ht
    induction t generalizing b with
    | nil =>
      rw [nil_mem_interleavings_iff] at ht
      subst ht
      exact Shuffle.nil
    | cons e t ih =>
      rw [cons_mem_interleavings_iff] at ht
      obtain ⟨hhead, ht⟩ := ht
      have hsh := ih _ ht
      obtain ⟨rest, hb⟩ : ∃ rest, b e.vfsName = strip e :: rest := by
        cases hbn : b e.vfsName with
        | nil => simp [hbn] at hhead
        | cons x rest =>
          rw [hbn, List.head?_cons, Option.some.injEq] at hhead
          exact ⟨rest, by rw [hhead]⟩
      cases hn : e.vfsName
      · rw [hn] at hb
        have hpop : Bundle.pop e.vfsName b = Function.update b false rest := by
          simp [Bundle.pop, hn, hb]
        rw [hpop] at hsh
        simp only [Function.update_self, ne_eq, Bool.true_eq_false, not_false_eq_true,
          Function.update_of_ne] at hsh
        rw [hb, List.map_cons, tag_strip hn]
        exact Shuffle.right e hsh
      · rw [hn] at hb
        have hpop : Bundle.pop e.vfsName b = Function.update b true rest := by
          simp [Bundle.pop, hn, hb]
        rw [hpop] at hsh
        simp only [Function.update_self, ne_eq, Bool.false_eq_true, not_false_eq_true,
          Function.update_of_ne] at hsh
        rw [hb, List.map_cons, tag_strip hn]
        exact Shuffle.left e hsh
  · intro h
    obtain ⟨h₁, h₂⟩ := project_of_shuffle h
      (by simp [vfsName_tag]) (by simp [vfsName_tag])
    funext m
    cases m
    · exact h₂.trans (map_strip_map_tag _ _)
    · exact h₁.trans (map_strip_map_tag _ _)

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving
