module

public import Silmaril.Elf.Sqlelf.SectionsSql.Claims.Defs
public import Silmaril.Elf.Sqlelf.SectionsSql.Thms

public section

namespace Silmaril.Proofs.Elf.Sqlelf.SectionsSql.Claims

open Silmaril.SQLite.Relational
open Silmaril.Elf (Parses parse)
open Silmaril.Elf.Sqlelf.SectionsSql
open Silmaril.Elf.Sqlelf.SectionsSql.Claims
open Silmaril.X86.Link (Blob)

theorem forall₂_exists_of_mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hrest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_exists_of_mem_left hrest h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem summary_eq_table_iff {path : String} {F : Blob} {ids : List (Option Int64)} :
    summary path F = .table ids ↔
      ∃ t, ofBlob semantics path F = .table t ∧ t.rows.map TableRow.rowId? = ids := by
  unfold summary
  split <;> simp_all

theorem summary_eq_invalid_iff {path : String} {F : Blob} :
    summary path F = .invalid ↔ parse F = none := by
  rw [← ofBlob_invalid_iff semantics path F]
  unfold summary
  split <;> simp_all

theorem summary_eq_unsupported_iff {path : String} {F : Blob} :
    summary path F = .unsupported ↔ Silmaril.Elf.Sqlelf.Sections.ofBlob path F = .unsupported := by
  rw [← ofBlob_unsupported_iff semantics path F]
  unfold summary
  split <;> simp_all

theorem cellsAt?_eq_some {path : String} {F : Blob} {k : Int64} {cs : List SqlValue}
    (h : cellsAt? path F k = some cs) :
    ∃ t, ofBlob semantics path F = .table t ∧
      ∃ row ∈ t.rows, row.rowId? = some k ∧ List.ofFn row.get = cs := by
  unfold cellsAt? at h
  split at h
  · rename_i t ht
    obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, ht, row, List.mem_of_find?_eq_some hrow,
      by simpa using List.find?_some hrow, rfl⟩
  · simp at h

/-- The cells of a claimed row are a parsed section's `elf_sections` row, encoded losslessly. -/
theorem cellsAt?_eq_some_section {path : String} {F : Blob} {k : Int64} {cs : List SqlValue}
    (h : cellsAt? path F k = some cs) :
    ∃ A, Parses F A ∧ ∃ sec ∈ A.sections, ∃ r,
      Silmaril.Elf.Sqlelf.Sections.row? path F.bytes sec = some r ∧
      ∃ v : Fin 6 → SqlValue, Encodes r v ∧ List.ofFn v = cs := by
  obtain ⟨t, ht, row, hmem, -, rfl⟩ := cellsAt?_eq_some h
  have hs : (ofBlob semantics path F).snapshot? = some (snapshot t) := by rw [ht]; rfl
  obtain ⟨A, hA, t', hst, hall, -⟩ := ofBlob_snapshot hs
  have ht' : t' = t := by
    have := congrArg (fun s : Snapshot ValueModel.sqlValue semantics => s.tables tableName) hst
    simp only [snapshot_tables] at this
    cases this
    rfl
  subst ht'
  obtain ⟨sec, hsec, r, hr, henc⟩ := forall₂_exists_of_mem_left hall hmem
  exact ⟨A, hA, sec, hsec, r, hr, row.get, henc, rfl⟩

end Silmaril.Proofs.Elf.Sqlelf.SectionsSql.Claims
