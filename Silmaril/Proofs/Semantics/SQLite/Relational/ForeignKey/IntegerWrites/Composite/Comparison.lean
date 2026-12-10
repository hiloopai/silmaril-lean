module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Defs

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (Scan model sem admitted coherentKey scalar_integer)
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

theorem scan (rev : Bool) : Scan (C := child) (P := parent) (pairs rev) := by
  intro cs ps p valid
  have covered : ∀ i ∈ key.columns, ∃ j, (j, i) ∈ pairs rev := by
    cases rev <;> decide
  exact exclusive_of_valid (pairs rev) key covered (.inr (List.mem_cons_self ..))
    (coherentKey parent key) cs ps p valid

theorem agrees (rev : Bool) (d : Store) :
    comparisonsAgree sem (pairs rev) d.c.rows d.p.rows = true := by
  simp only [comparisonsAgree, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro c _
  by_cases hc : ∃ k ∈ pairs rev, (rel rev).childNull c k = true
  · exact .inl hc
  right
  intro p _
  by_cases hp : ∃ k ∈ pairs rev, (rel rev).parentNull p k = true
  · exact .inl hp
  right
  intro k hk
  rcases admitted (c.get k.1) (c.cell k.1).property with n | ⟨a, ha⟩
  · exact (hc ⟨k, hk, by change model.isNull (c.get k.1) = true; rw [n]; rfl⟩).elim
  rcases admitted (p.get k.2) (p.cell k.2).property with n | ⟨b, hb⟩
  · exact (hp ⟨k, hk, by change model.isNull (p.get k.2) = true; rw [n]; rfl⟩).elim
  change compareChild (.strict .integer) none (c.get k.1) (p.get k.2) =
    some (decide (c.get k.1 = p.get k.2))
  simp [ha, hb, scalar_integer]

theorem partial_null (rev : Bool) (c : TableRow model child) (ps : List (TableRow model parent))
    (h : c.get 0 = .null ∨ c.get 1 = .null) : (rel rev).Satisfied ps c := by
  left
  rcases h with h | h
  · refine ⟨(0, if rev then 1 else 0), by cases rev <;> decide, ?_⟩
    change model.isNull (c.get 0) = true
    rw [h]
    rfl
  · refine ⟨(1, if rev then 0 else 1), by cases rev <;> decide, ?_⟩
    change model.isNull (c.get 1) = true
    rw [h]
    rfl

theorem resolved (rev : Bool) : resolve (explicit (fk rev)) parent [] = some (pairs rev) := by
  cases rev <;> decide

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite
