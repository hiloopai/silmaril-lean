module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.TextNoCase

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.TextNoCase
open Silmaril.Relational.ForeignKey (Relation)

private theorem bytes (a : Text) (h : supported (.text a) = true) :
    collationBytes "nocase" a = some (fold a) := by
  simp only [supported, Bool.and_eq_true] at h
  simp only [collationBytes, h.1.1, h.1.2, h.2, fold]
  rfl

private theorem lower : "nocase".toLower = "nocase" := by decide_cbv

theorem scalar_text_nocase (a b : Text) (ha : supported (.text a) = true)
    (hb : supported (.text b) = true) :
    compareChild (.strict .text) (some "nocase") (.text a) (.text b) =
      some (fold a == fold b) := by
  simp [compareChild, parentAffinity, Affinity.apply, StrictType.affinity, SqlValue.storageClass,
    Except.toOption, lower, bytes a ha, bytes b hb]

private theorem cases_of_supported {v : SqlValue} (h : supported v = true) :
    v = .null ∨ ∃ t, v = .text t := by
  cases v <;> simp_all [supported]

private theorem comparison {a b : SqlValue} (ha : supported a = true) (hb : supported b = true) :
    ∃ equal, compareChild (.strict .text) (some "nocase") a b = some equal ∧
      (equal = true ↔ Matches a b) := by
  rcases cases_of_supported ha with rfl | ⟨x, rfl⟩ <;>
    rcases cases_of_supported hb with rfl | ⟨y, rfl⟩
  case inr.inr => exact ⟨_, scalar_text_nocase x y ha hb, beq_iff_eq⟩
  all_goals
    refine ⟨false, ?_, by simp [Matches]⟩
    simp [compareChild, lower, parentAffinity, StrictType.affinity, SqlValue.storageClass,
      Affinity.apply, Except.toOption, SelectWhere.checkedEqual]

theorem text_nocase_agrees (d : Store) (h : d.admitted = true) :
    comparisonsAgree sem pairs d.c.rows d.p.rows = true := by
  simp only [Store.admitted, Bool.and_eq_true, List.all_eq_true] at h
  simp only [comparisonsAgree, pairs, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    List.mem_singleton, beq_iff_eq, forall_eq, exists_eq_left]
  intro c hc
  right
  intro p hp
  right
  obtain ⟨equal, he, _⟩ := comparison (h.1 c hc) (h.2 p hp)
  change compareChild (.strict .text) (some "nocase") (c.get 0) (p.get 0) =
    some (compareChild (.strict .text) (some "nocase") (c.get 0) (p.get 0) == some true)
  rw [he]
  cases equal <;> rfl

private theorem equal_iff {a b : SqlValue} (ha : supported a = true) (hb : supported b = true) :
    sem.foreignEqual (.strict .text) (some "nocase") a b = true ↔ Matches a b := by
  obtain ⟨equal, he, hm⟩ := comparison ha hb
  simpa [sem, he] using hm

private theorem not_null {a b : SqlValue} (h : Matches a b) :
    model.isNull a = false ∧ model.isNull b = false := by
  cases a <;> cases b <;> simp [Matches] at h
  exact ⟨rfl, rfl⟩

theorem parent_conflict_iff (a b : TableRow model parent)
    (ha : supported (a.get 0) = true) (hb : supported (b.get 0) = true) :
    parent.keyConflict model sem key a b = true ↔ Matches (a.get 0) (b.get 0) := by
  simp only [TableSchema.keyConflict, key, Key.columns, List.all_eq_true, List.mem_singleton,
    forall_eq, Bool.and_eq_true, Bool.not_eq_true']
  change (_ ∧ _) ∧ sem.foreignEqual (.strict .text) (some "nocase") (a.get 0) (b.get 0) = true ↔ _
  rw [equal_iff ha hb]
  exact ⟨And.right, fun h => ⟨not_null h, h⟩⟩

theorem row_iff (d : Store) (h : d.admitted = true) (c : TableRow model child)
    (hc : c ∈ d.c.rows) : rel.Satisfied d.p.rows c ↔ Satisfied d c := by
  simp only [Store.admitted, Bool.and_eq_true, List.all_eq_true] at h
  have exempt : rel.Exempt c ↔ c.get 0 = .null := by
    simp only [Relation.Exempt, rel, relation, pairs, List.mem_singleton, exists_eq_left]
    cases c.get 0 <;> simp [model, ValueModel.sqlValue, SqlValue.storageClass]
  have witness (p : TableRow model parent) (hp : p ∈ d.p.rows) :
      rel.Witness c p ↔ Matches (c.get 0) (p.get 0) := by
    simp only [Relation.Witness, rel, relation, pairs, List.mem_singleton, forall_eq]
    change _ ∧ sem.foreignEqual (.strict .text) (some "nocase") (c.get 0) (p.get 0) = true ↔ _
    rw [equal_iff (h.1 c hc) (h.2 p hp)]
    exact ⟨And.right, fun m => ⟨(not_null m).2, m⟩⟩
  simp only [Relation.Satisfied, Satisfied, exempt]
  exact or_congr_right (exists_congr fun p => and_congr_right fun hp => witness p hp)

theorem catalog_iff (d : Store) :
    d.snapshot.ForeignKeysValid ↔ fk.holds d.snapshot.tables d.c = true := by
  constructor
  · intro h
    exact List.all_eq_true.mp (h "c" child d.c rfl) fk (List.mem_cons_self ..)
  · intro h name decl table found
    simp only [Store.snapshot] at found
    split at found
    · cases found
      change [fk].all _ = true
      simp [h]
    split at found
    · cases found
      rfl
    · contradiction

end Silmaril.Proofs.SQLite.Relational.ForeignKey.TextNoCase
