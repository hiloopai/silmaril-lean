module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Comparison

public section

namespace Silmaril.SQLite.Relational.ForeignKey.TextNoCase

/-- The complete logical catalog has just the inherited UNIQUE key. -/
theorem resolved : candidates parent fk.parentTable [] = [[0]] ∧
    fk.resolveParent parent = some pairs ∧ resolve (explicit fk) parent [] = some pairs :=
  ⟨rfl, by decide, by decide⟩

theorem sole_key (d : Store) (names : List String) :
    candidates parent fk.parentTable (names.filterMap d.snapshot.objects.indices) = [[0]] := by
  simpa [Store.snapshot] using resolved.1

theorem wellFormed (d : Store) : WellFormed d.snapshot.catalog (explicit fk) :=
  ⟨parent, [], rfl, congrArg Option.isSome resolved.2.2⟩

theorem parent_text_affinity (a : Text) :
    (parentAffinity (parent.kind 0)).apply (.text a) = .ok (.text a) := rfl

/-- Only ASCII A-Z change. The child column's RTRIM never enters this lookup. -/
theorem scalar_text_nocase (a b : Text) (ha : supported (.text a) = true)
    (hb : supported (.text b) = true) :
    compareChild (.strict .text) (some "nocase") (.text a) (.text b) =
      some (fold a == fold b) :=
  Proofs.SQLite.Relational.ForeignKey.TextNoCase.scalar_text_nocase a b ha hb

theorem parent_conflict_iff (a b : TableRow model parent)
    (ha : supported (a.get 0) = true) (hb : supported (b.get 0) = true) :
    parent.keyConflict model sem key a b = true ↔ Matches (a.get 0) (b.get 0) :=
  Proofs.SQLite.Relational.ForeignKey.TextNoCase.parent_conflict_iff a b ha hb

variable (d : Store)

theorem text_nocase_agrees (h : d.admitted = true) :
    comparisonsAgree sem pairs d.c.rows d.p.rows = true :=
  Proofs.SQLite.Relational.ForeignKey.TextNoCase.text_nocase_agrees d h

theorem row_iff (h : d.admitted = true) (c : TableRow model child) (hc : c ∈ d.c.rows) :
    rel.Satisfied d.p.rows c ↔ Satisfied d c :=
  Proofs.SQLite.Relational.ForeignKey.TextNoCase.row_iff d h c hc

theorem catalog_iff : d.snapshot.ForeignKeysValid ↔ rel.Holds d.c.rows d.p.rows :=
  (Proofs.SQLite.Relational.ForeignKey.TextNoCase.catalog_iff d).trans
    (catalog_holds_iff d.snapshot.tables d.c d.p fk pairs rfl resolved.2.1)

/-- Each child is NULL or has a non-NULL parent with equal ASCII-folded UTF-8 bytes. -/
theorem text_nocase_holds_iff (h : d.admitted = true) :
    d.snapshot.ForeignKeysValid ↔ ∀ c ∈ d.c.rows, Satisfied d c := by
  rw [catalog_iff]
  exact forall_congr' fun c => imp_congr_right fun hc => row_iff d h c hc

theorem violation_iff (h : d.admitted = true) (c : TableRow model child) :
    c ∈ rel.violations d.c.rows d.p.rows ↔ c ∈ d.c.rows ∧ ¬Satisfied d c :=
  (rel.mem_violations _ _ c).trans (and_congr_right fun hc => not_congr (row_iff d h c hc))

theorem checked_zero_iff (h : d.admitted = true) :
    checkedCount sem pairs d.c.rows d.p.rows = some 0 ↔ ∀ c ∈ d.c.rows, Satisfied d c := by
  simp only [checkedCount_zero_iff, text_nocase_agrees d h, true_and]
  exact (catalog_iff d).symm.trans (text_nocase_holds_iff d h)

theorem empty_diagnostics_iff (h : d.admitted = true) :
    diagnostics model sem d.snapshot [] "c" d.c (explicit fk) 0 = some [] ↔
      ∀ c ∈ d.c.rows, Satisfied d c :=
  (diagnostics_empty_iff d.snapshot [] "c" d.c d.p (explicit fk) 0 pairs rfl resolved.2.2).trans
    ((catalog_iff d).symm.trans (text_nocase_holds_iff d h))

end Silmaril.SQLite.Relational.ForeignKey.TextNoCase
