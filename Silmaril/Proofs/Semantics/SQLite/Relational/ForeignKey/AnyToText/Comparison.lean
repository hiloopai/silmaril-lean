module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.AnyToText.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.AnyToText.Decimal

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.AnyToText

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.AnyToText
open Silmaril.SQLite.Relational.ForeignKey.TextNoCase (model sem parent fk)
open Silmaril.Relational.ForeignKey (Relation)

theorem scalar_integer_text (i : Int64) (p : Text) (hp : TextNoCase.supported (.text p) = true) :
    compareChild (.strict .text) (some "nocase") (.integer i) (.text p) =
      some (decimalBytes i == p.bytes.data.toList) := by
  change compareChild (.strict .text) (some "nocase") (.text (.utf8 (toString i.toInt)))
    (.text p) = _
  rw [TextNoCase.scalar_text_nocase _ _ (rendered_supported i) hp, rendered_fold]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using decimal_match i p

theorem comparison {a b : SqlValue} (ha : supported a = true) (hb : TextNoCase.supported b = true) :
    compareChild (.strict .text) (some "nocase") a b = some (matchesKey a b) := by
  cases a <;> cases b <;> try contradiction
  case integer.text i p => exact scalar_integer_text i p hb
  case text.text c p => exact TextNoCase.scalar_text_nocase c p ha hb
  all_goals
    have lower : "nocase".toLower = "nocase" := by decide_cbv
    simp [matchesKey, compareChild, lower, parentAffinity, StrictType.affinity, SqlValue.storageClass,
      Affinity.apply, Except.toOption, SelectWhere.checkedEqual]

theorem agrees (d : Store) (h : d.admitted = true) :
    comparisonsAgree sem pairs d.c.rows d.p.rows = true := by
  simp only [Store.admitted, Bool.and_eq_true, List.all_eq_true] at h
  simp only [comparisonsAgree, pairs, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    List.mem_singleton, beq_iff_eq, forall_eq, exists_eq_left]
  intro c hc
  right
  intro p hp
  right
  change compareChild (.strict .text) (some "nocase") (c.get 0) (p.get 0) =
    some (compareChild (.strict .text) (some "nocase") (c.get 0) (p.get 0) == some true)
  rw [comparison (h.1 c hc) (h.2 p hp)]
  cases matchesKey (c.get 0) (p.get 0) <;> rfl

theorem row_ok (d : Store) (h : d.admitted = true) (c : TableRow model child)
    (hc : c ∈ d.c.rows) : rel.ok d.p.rows c = satisfied d c := by
  simp only [Store.admitted, Bool.and_eq_true, List.all_eq_true] at h
  have witness (p : TableRow model parent) (hp : p ∈ d.p.rows) :
      rel.witness c p = matchesKey (c.get 0) (p.get 0) := by
    simp only [Relation.witness, rel, relation, pairs, List.all_cons, List.all_nil, Bool.and_true]
    change (!model.isNull (p.get 0) &&
      (compareChild (.strict .text) (some "nocase") (c.get 0) (p.get 0) == some true)) = _
    rw [comparison (h.1 c hc) (h.2 p hp)]
    cases p.get 0 <;> simp [model, ValueModel.sqlValue, SqlValue.storageClass, matchesKey]
  have exempt : rel.components.any (rel.childNull c) = model.isNull (c.get 0) := by
    simp [rel, pairs, relation]
  apply Bool.eq_iff_iff.mpr
  simp only [Relation.ok, satisfied, exempt, Bool.or_eq_true, List.any_eq_true]
  exact or_congr_right (exists_congr fun p => and_congr_right fun hp => by rw [witness p hp])

theorem catalog_iff (d : Store) :
    d.snapshot.ForeignKeysValid ↔ rel.Holds d.c.rows d.p.rows := by
  have binding : fk.holds d.snapshot.tables d.c = true ↔ rel.Holds d.c.rows d.p.rows :=
    catalog_holds_iff d.snapshot.tables d.c d.p fk pairs rfl TextNoCase.resolved.2.1
  rw [← binding]
  constructor
  · intro h
    exact List.all_eq_true.mp (h "c" AnyToText.child d.c rfl) fk (List.mem_cons_self ..)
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

end Silmaril.Proofs.SQLite.Relational.ForeignKey.AnyToText
