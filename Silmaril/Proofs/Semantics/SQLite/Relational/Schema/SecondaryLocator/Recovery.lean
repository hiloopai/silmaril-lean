module

public import Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Defs

public section

namespace Silmaril.Proofs.SQLite.Schema.SecondaryLocator

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved
open Silmaril.SQLite.Relational.Resolved.SecondaryLocator

variable {L : Language} {t : Table L} {i : Fin t.created.length} (p : Plan t i)

theorem selected : plan? t i = some p := by
  unfold plan?
  split
  · rename_i pk k hl hk
    have : pk = p.primary := Layout.withoutRowid.inj (hl.symm.trans p.clustered)
    have : k = p.key := Option.some.inj (hk.symm.trans p.columns)
    subst pk; subst k
    rw [dite_eq_left ⟨Option.isNone_iff_eq_none.mpr p.full, p.distinct⟩]
  · rename_i h
    exact (h p.primary p.key p.clustered p.columns).elim

private theorem mapM_some {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : xs.map f = ys.map some := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, zs, hz, h⟩ := h
    cases h
    simp [hy, ih _ hz]

theorem key_spec : t.created[i].terms.columns.map Term.asColumn? = p.key.columns.map some := by
  have h := p.columns
  simp only [columns?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨first, hf, rest, hr, h⟩ := h
  have he : (⟨first, rest⟩ : ColumnKey _) = p.key := Option.some.inj h
  rw [← he]
  simp only [Key.columns, List.map_cons, hf, mapM_some _ _ _ hr]

theorem slot_matches (j : Fin p.primary.columns.length) :
    identity (p.fields.get (p.slot j)) = identity (p.primary.columns.get j) := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem (p.covered _ (List.get_mem _ j)))
  simpa only [List.getElem_map, List.get_eq_getElem, Plan.slot] using h

theorem slot_injective : Function.Injective p.slot := by
  have hi : Function.Injective (identity ∘ p.primary.columns.get) := by
    rw [← List.nodup_ofFn, ← List.map_ofFn, List.ofFn_get]
    exact p.distinct
  intro j k h
  apply hi
  simp only [Function.comp_apply, ← slot_matches p, h]

theorem slot_in_key (j : Fin p.primary.columns.length) :
    (p.slot j).val < p.key.columns.length ↔
      identity (p.primary.columns.get j) ∈ p.key.columns.map identity := by
  simp only [Plan.slot, Plan.fields, List.map_append, List.idxOf_append, List.length_map]
  split
  · rename_i h
    exact iff_of_true (by simpa using List.idxOf_lt_length_of_mem h) h
  · rename_i h
    exact iff_of_false (by omega) h

theorem recover_pk {α : Type} (row : Fin t.width → α) :
    p.gather? (p.fields.map fun k => row k.value) =
      some (p.primary.columns.map fun k => row k.value) := by
  simp only [Plan.gather?, List.length_map, ↓reduceDIte, Option.some.injEq]
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have h := congrArg Prod.fst (slot_matches p ⟨j, by simpa using h₂⟩)
    simpa [List.get_eq_getElem, identity] using congrArg row h

end Silmaril.Proofs.SQLite.Schema.SecondaryLocator
