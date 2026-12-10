module
public import Silmaril.Formats.Sqlite.Integrity.PointerMap.Defs
import Mathlib.Data.List.Perm.Basic
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.PointerMap
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.PointerMap

variable (image : File.Image) (claims : Ownership.Claims) (edges : Edges)

theorem checkClaims_ok_iff :
    checkClaims image claims edges = .ok () ↔ Agrees image claims edges := by
  have prior : Ownership.classify (Ownership.Frame.ofImage image) claims =
      .unsupported .pointerMapEntries ↔
      (Ownership.Frame.ofImage image).Admitted ∧ image.header.autoVacuum = true ∧
        Ownership.Exact (Ownership.Frame.ofImage image) claims := by
    simp [Ownership.classify_unsupported_iff, Ownership.Frame.ofImage]
  have entries : (expected claims edges).find? (fun e => decide (¬e.Matches image)) = none ↔
      ∀ e ∈ expected claims edges, e.Matches image := by
    simp [List.find?_eq_none]
  simp only [checkClaims, ite_eq_iff, reduceCtorEq, and_false, false_or, not_not, prior]
  constructor
  · rintro ⟨⟨a, v, ex⟩, f, l, m, e⟩
    split at e
    next he => exact ⟨a, v, ex, f, l, m, entries.mp he⟩
    · contradiction
  · intro h
    refine ⟨⟨h.admitted, h.autoVacuum, h.exact⟩, h.freelist, h.linked, h.largest, ?_⟩
    rw [entries.mpr h.entries]

private theorem chain_pages (kind : File.PointerKind) (parent : Nat) (pages : List Nat) :
    (chainEntries kind parent pages).map Expected.page = pages := by
  induction pages generalizing kind parent with
  | nil => rfl
  | cons p ps ih => simp [chainEntries, ih]

theorem pages_perm (h : WellLinked claims edges) :
    ((expected claims edges).map Expected.page).Perm claims.pages := by
  simp only [expected, Ownership.Claims.pages, Ownership.Claims.entries, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, List.map_id', chain_pages]
  apply List.Perm.append_right
  apply List.Perm.append_left
  apply List.Perm.flatMap_left
  intro tree ht
  simpa [treeEntries, Function.comp_def] using (h.2.1 tree ht).1.cons tree.root

end Silmaril.Proofs.Formats.Sqlite.Integrity.PointerMap
