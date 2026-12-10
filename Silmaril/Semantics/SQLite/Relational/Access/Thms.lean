module

public import Silmaril.Semantics.SQLite.Relational.Access.Defs

/-!
# Theorems for syntactic resource access maps

## Transport laws

* `ColumnAccess.transport_id`: identity column renaming preserves column access.
* `ColumnSet.transport_id`: identity column renaming preserves column sets.
* `TableAccess.transport_id`: identity column renaming preserves table access.

## Algebraic laws

* `ColumnSet.union_empty_left`, `ColumnSet.union_empty_right`: empty is a unit.
* `TableAccess.union_empty_left`, `TableAccess.union_empty_right`: empty is a unit.
* `TableAccess.touch_eq`: touch is reads ++ writes.

## Point-read shape properties

Properties of the `ofPointRead` builder (§ 8 of `Defs.lean`), which
hardcodes the access shape of `SELECT column FROM table WHERE rowid = ?1`:

* `ofPointRead_isReadOnly`: the resulting map is read-only.
* `ofPointRead_reads_explicit`: the explicit column is in the read set.
* `ofPointRead_reads_rowset`: the rowset marker is in the read set.
* `ofPointRead_no_writes`: the write set is empty.
* `ofPointRead_other_empty`: no other table is accessed.

These are definitional properties of the builder, not soundness theorems
relating it to the evaluator's actual access.  A concrete frame theorem
(`Frames` instance for `ofPointRead` against the evaluator) requires
connecting to the concrete evaluator (task 92b08832) and is deferred.

## Generic builder properties

* `selectWildcard_isReadOnly`: wildcard SELECT builder is read-only.
* `deleteAccess_writes_rowset`: DELETE builder writes rowset.
* `ddlAccess_writes_schema`: DDL builder writes schema.

## Framing

* `empty_frames`: the empty map frames every table.  This is vacuously
  true: since `AccessMap.empty.access t = .empty` for every `t`, the
  `Overapproximates` hypothesis forces `actual t` to also be empty.
  It is NOT a non-trivial soundness result.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Access

-- ============================================================
-- § 1. ColumnAccess transport laws
-- ============================================================

theorem ColumnAccess.transport_id (a : ColumnAccess) :
    a.transport ⟨_root_.id⟩ = a := by
  cases a <;> rfl

-- ============================================================
-- § 2. ColumnSet laws
-- ============================================================

theorem ColumnSet.transport_id (s : ColumnSet) :
    s.transport ⟨_root_.id⟩ = s := by
  cases s with | mk accesses =>
  simp only [ColumnSet.transport, ColumnSet.mk.injEq]
  induction accesses with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map]
    exact ⟨ColumnAccess.transport_id a, ih⟩

theorem ColumnSet.union_empty_left (s : ColumnSet) :
    ColumnSet.empty ++ s = s := by
  cases s; simp [ColumnSet.empty, Append.append, ColumnSet.union]

theorem ColumnSet.union_empty_right (s : ColumnSet) :
    s ++ ColumnSet.empty = s := by
  cases s
  simp [ColumnSet.empty, Append.append, ColumnSet.union, List.append_nil]

theorem ColumnSet.mem_union_left {a : ColumnAccess} {s₁ s₂ : ColumnSet}
    (h : a ∈ s₁) : a ∈ (s₁ ++ s₂) :=
  List.mem_append_left _ h

theorem ColumnSet.mem_union_right {a : ColumnAccess} {s₁ s₂ : ColumnSet}
    (h : a ∈ s₂) : a ∈ (s₁ ++ s₂) :=
  List.mem_append_right _ h

-- ============================================================
-- § 3. TableAccess laws
-- ============================================================

theorem TableAccess.transport_id (ta : TableAccess) :
    ta.transport ⟨_root_.id⟩ = ta := by
  simp [TableAccess.transport, ColumnSet.transport_id]

theorem TableAccess.union_empty_left (ta : TableAccess) :
    TableAccess.empty ++ ta = ta := by
  cases ta
  simp [TableAccess.empty, Append.append, TableAccess.union,
        ColumnSet.union_empty_left]

theorem TableAccess.union_empty_right (ta : TableAccess) :
    ta ++ TableAccess.empty = ta := by
  cases ta
  simp [TableAccess.empty, Append.append, TableAccess.union,
        ColumnSet.union_empty_right]

theorem TableAccess.touch_eq (ta : TableAccess) :
    ta.touch = ta.reads ++ ta.writes := rfl

-- ============================================================
-- § 4. Point-read shape properties (definitional, not soundness)
-- ============================================================

theorem ofPointRead_isReadOnly (database table column : String) :
    (ofPointRead database table column).isReadOnly = true := by
  simp only [ofPointRead, AccessMap.isReadOnly, List.all_cons, List.all_nil,
             Bool.and_true, beq_self_eq_true, Bool.true_eq, ite_true,
             TableAccess.readOnly, ColumnSet.empty, ColumnSet.isEmpty, List.isEmpty]

theorem ofPointRead_reads_explicit (database table column : String) :
    ColumnAccess.explicit column ∈
      (ofPointRead database table column).readsOf ⟨database, table⟩ := by
  simp only [ofPointRead, AccessMap.readsOf, beq_self_eq_true, ite_true,
             TableAccess.readOnly, Membership.mem, ColumnSet.mem, List.mem_cons,
             List.mem_singleton]
  left; rfl

theorem ofPointRead_reads_rowset (database table column : String) :
    ColumnAccess.rowset ∈
      (ofPointRead database table column).readsOf ⟨database, table⟩ := by
  simp only [ofPointRead, AccessMap.readsOf, beq_self_eq_true, ite_true,
             TableAccess.readOnly, Membership.mem, ColumnSet.mem, List.mem_cons,
             List.mem_singleton]
  right; left; rfl

theorem ofPointRead_no_writes (database table column : String) :
    ((ofPointRead database table column).writesOf ⟨database, table⟩).isEmpty = true := by
  simp only [ofPointRead, AccessMap.writesOf, beq_self_eq_true, ite_true,
             TableAccess.readOnly, ColumnSet.empty, ColumnSet.isEmpty, List.isEmpty]

/-- The point-read access map does not access any other table. -/
theorem ofPointRead_other_empty (database table column : String)
    (t : QualifiedTable) (h : t ≠ ⟨database, table⟩) :
    (ofPointRead database table column).access t = .empty := by
  simp only [ofPointRead]
  split
  · next heq => exact absurd (BEq.eq_of_beq heq) h
  · rfl

-- ============================================================
-- § 5. Generic builder properties (definitional)
-- ============================================================

theorem selectWildcard_isReadOnly (database table : String) :
    (selectWildcard database table).isReadOnly = true := by
  simp only [selectWildcard, AccessMap.ofTable, AccessMap.isReadOnly,
             List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true,
             Bool.true_eq, ite_true,
             TableAccess.readOnly, ColumnSet.empty, ColumnSet.isEmpty, List.isEmpty]

theorem deleteAccess_writes_rowset (database table : String) (preds : List String) :
    ColumnAccess.rowset ∈
      (deleteAccess database table preds).writesOf ⟨database, table⟩ := by
  simp only [deleteAccess, AccessMap.ofTable, AccessMap.writesOf,
             beq_self_eq_true, ite_true, Membership.mem, ColumnSet.mem,
             List.mem_cons, List.mem_singleton]
  left; rfl

theorem ddlAccess_writes_schema (database table : String) :
    ColumnAccess.schema ∈
      (ddlAccess database table).writesOf ⟨database, table⟩ := by
  simp only [ddlAccess, AccessMap.ofTable, AccessMap.writesOf, TableAccess.writeOnly,
             beq_self_eq_true, ite_true, Membership.mem, ColumnSet.mem,
             List.mem_cons, List.mem_singleton]
  left; rfl

-- ============================================================
-- § 6. Framing
-- ============================================================

/-- The empty access map frames every table: if a sound overapproximation
    says nothing is accessed, then nothing is actually accessed.
    Vacuously true—`AccessMap.empty.access t = .empty` for all `t`, so
    the `Overapproximates` hypothesis forces `actual t` to be empty. -/
theorem empty_frames (actual : QualifiedTable → TableAccess) (t : QualifiedTable) :
    AccessMap.empty.Frames actual t := by
  intro ⟨hreads, hwrites⟩ _
  -- Every read and write in `actual t` would have to be in the empty list,
  -- which is impossible, so both must be empty.
  suffices hr : (actual t).reads.accesses = [] ∧ (actual t).writes.accesses = [] by
    simp only [TableAccess.isEmpty, ColumnSet.isEmpty, Bool.and_eq_true, List.isEmpty_iff]
    exact hr
  constructor
  · exact List.eq_nil_of_forall_not_mem fun a h =>
      List.not_mem_nil a (hreads t a h)
  · exact List.eq_nil_of_forall_not_mem fun a h =>
      List.not_mem_nil a (hwrites t a h)

end Silmaril.SQLite.Relational.Access
