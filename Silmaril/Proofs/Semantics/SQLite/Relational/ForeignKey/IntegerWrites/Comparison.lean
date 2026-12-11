module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Defs

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

theorem perm_valid (t : TableSchema Affinity Unit) {xs ys : List (TableRow model t)}
    (h : t.TableValid model sem xs) (perm : xs.Perm ys) : t.TableValid model sem ys := by
  refine ⟨fun r m => h.1 r (perm.mem_iff.mpr m), perm.pairwise h.2 ?_⟩
  intro x y
  have swap (k : Key t.Index) : t.keyConflict model sem k x y = t.keyConflict model sem k y x := by
    apply Bool.eq_iff_iff.mpr
    simp only [TableSchema.keyConflict, sem, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    grind
  have ids : (x.rowId?.isNone || x.rowId? != y.rowId?) =
      (y.rowId?.isNone || y.rowId? != x.rowId?) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, bne_iff_ne]
    grind
  simp only [TableSchema.distinctRows, swap, ids, imp_self]

theorem coherentKey (t : TableSchema Affinity Unit) (k : Key t.Index) : Coherent model sem t k := by
  intro i _ c p q _ _ _ ep eq
  simp only [sem, decide_eq_true_eq] at *
  exact ep.symm.trans eq

theorem scalar_integer (a b : Int64) :
    compareChild (.strict .integer) none (.integer a) (.integer b) = some (decide (a = b)) := by
  have coll : "binary".toLower = "binary" := by decide_cbv
  simp [compareChild, coll, parentAffinity, StrictType.affinity, SqlValue.storageClass,
    Affinity.apply, Affinity.apply.applyNumeric, SelectWhere.checkedEqual, Except.toOption]
  split <;> simp_all

theorem admitted (v : SqlValue)
    (h : (DeclaredColumnType.strict .integer).accepts model v = true) :
    v = .null ∨ ∃ k, v = .integer k := by
  cases v <;> simp [DeclaredColumnType.accepts, model, ValueModel.sqlValue,
    SqlValue.storageClass, StrictType.accepts] at *

theorem agreesWith (refs : List (ForeignKey (Fin 1)))
    (cs : List (TableRow model (childWith refs))) (ps : List Parent) :
    comparisonsAgree (child := childWith refs) (parent := parent) sem [(0, 0)] cs ps = true := by
  simp only [comparisonsAgree, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    List.mem_singleton, beq_iff_eq, forall_eq, exists_eq_left]
  intro c _
  rcases admitted (c.get 0) (c.cell 0).property with h | ⟨a, hc⟩
  · left
    change model.isNull (c.get 0) = true
    rw [h]
    rfl
  right
  intro p _
  rcases admitted (p.get 0) (p.cell 0).property with h | ⟨b, hp⟩
  · left
    change model.isNull (p.get 0) = true
    rw [h]
    rfl
  right
  change compareChild (.strict .integer) none (c.get 0) (p.get 0) =
    some (decide (c.get 0 = p.get 0))
  simp [hc, hp, scalar_integer]

theorem exclusive (cs : List Child) (ps : List Parent) (p : Parent)
    (valid : parent.TableValid model sem (p :: ps)) :
    Silmaril.Relational.ForeignKey.Exclusive rel cs ps p := by
  exact exclusive_of_valid pairs parentKey (by simp [pairs, parentKey, Key.columns])
    (.inl rfl) (coherentKey parent parentKey) cs ps p valid

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites
