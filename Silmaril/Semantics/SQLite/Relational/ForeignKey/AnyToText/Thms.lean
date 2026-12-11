module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.AnyToText.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.AnyToText.Decimal
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.AnyToText.Comparison

public section

namespace Silmaril.SQLite.Relational.ForeignKey.AnyToText

open TextNoCase (parent fk model sem)

theorem resolved : child.foreignKeys = [fk] ∧ candidates parent fk.parentTable [] = [[0]] ∧
    fk.resolveParent parent = some pairs ∧ resolve (explicit fk) parent [] = some pairs :=
  ⟨rfl, TextNoCase.resolved⟩

theorem signed_range (i : Int64) : -(2^63) ≤ i.toInt ∧ i.toInt < 2^63 :=
  ⟨i.le_toInt, i.toInt_lt⟩

/-- Every integer in the stated range is represented exactly. -/
theorem signed_roundtrip (n : Int) (lo : -(2^63) ≤ n) (hi : n < 2^63) :
    (Int64.ofInt n).toInt = n := Int64.toInt_ofInt_of_le lo hi

theorem magnitude_digits (i : Int64) :
    let ds := Nat.toDigits 10 i.toInt.natAbs
    0 < ds.length ∧ ds.length ≤ 19 ∧ Nat.ofDigitChars 10 ds 0 = i.toInt.natAbs ∧
      (ds.head? = some '0' ↔ i.toInt = 0) :=
  Proofs.SQLite.Relational.ForeignKey.AnyToText.magnitude_digits i

/-- The lookup copy uses signed, unpadded decimal. STRICT ANY storage is unchanged. -/
theorem integer_affinity (i : Int64) :
    (ColumnType.strict .any).apply (.integer i) = .ok (.integer i) ∧
    (parentAffinity (parent.kind 0)).apply (.integer i) = .ok (.text (.utf8 (toString i.toInt))) :=
  ⟨rfl, rfl⟩

theorem rendered_bytes (i : Int64) :
    (Text.utf8 (toString i.toInt)).bytes.data.toList = decimalBytes i :=
  Proofs.SQLite.Relational.ForeignKey.AnyToText.rendered_bytes i

theorem rendered_supported (i : Int64) :
    TextNoCase.supported (.text (.utf8 (toString i.toInt))) = true :=
  Proofs.SQLite.Relational.ForeignKey.AnyToText.rendered_supported i

theorem scalar_integer_text (i : Int64) (p : Text) (hp : TextNoCase.supported (.text p) = true) :
    compareChild (.strict .text) (some "nocase") (.integer i) (.text p) =
      some (decimalBytes i == p.bytes.data.toList) :=
  Proofs.SQLite.Relational.ForeignKey.AnyToText.scalar_integer_text i p hp

theorem comparison {a b : SqlValue} (ha : supported a = true) (hb : TextNoCase.supported b = true) :
    compareChild (.strict .text) (some "nocase") a b = some (matchesKey a b) :=
  Proofs.SQLite.Relational.ForeignKey.AnyToText.comparison ha hb

variable (d : Store) (h : d.admitted = true)

include h

theorem agrees : comparisonsAgree sem pairs d.c.rows d.p.rows = true :=
  Proofs.SQLite.Relational.ForeignKey.AnyToText.agrees d h

theorem row_iff (c : TableRow model child) (hc : c ∈ d.c.rows) :
    rel.Satisfied d.p.rows c ↔
      c.get 0 = .null ∨ ∃ p ∈ d.p.rows, matchesKey (c.get 0) (p.get 0) = true := by
  rw [← rel.ok_iff, Proofs.SQLite.Relational.ForeignKey.AnyToText.row_ok d h c hc]
  simp only [satisfied, Bool.or_eq_true, List.any_eq_true]
  cases c.get 0 <;> simp [model, ValueModel.sqlValue, SqlValue.storageClass]

theorem any_to_text_holds_iff :
    d.snapshot.ForeignKeysValid ↔ ∀ c ∈ d.c.rows,
      c.get 0 = .null ∨ ∃ p ∈ d.p.rows, matchesKey (c.get 0) (p.get 0) = true := by
  rw [Proofs.SQLite.Relational.ForeignKey.AnyToText.catalog_iff]
  exact forall_congr' fun c => imp_congr_right fun hc => row_iff d h c hc

theorem violations_eq : rel.violations d.c.rows d.p.rows = violations d :=
  List.filter_congr fun c hc =>
    congrArg Bool.not (Proofs.SQLite.Relational.ForeignKey.AnyToText.row_ok d h c hc)

theorem checked_count : checkedCount sem pairs d.c.rows d.p.rows = some (violations d).length := by
  simp only [checkedCount, agrees d h, ↓reduceIte]
  exact congrArg (fun rows => some rows.length) (violations_eq d h)

theorem diagnostics_eq :
    diagnostics model sem d.snapshot [] "c" d.c (explicit fk) 0 =
      some ((violations d).map fun c => ⟨"c", c.rowId?, "p", 0⟩) := by
  rw [← violations_eq d h]
  rfl

theorem checked_zero_iff :
    checkedCount sem pairs d.c.rows d.p.rows = some 0 ↔ d.snapshot.ForeignKeysValid := by
  simp only [checkedCount_zero_iff, agrees d h, true_and]
  exact (Proofs.SQLite.Relational.ForeignKey.AnyToText.catalog_iff d).symm

theorem empty_diagnostics_iff :
    diagnostics model sem d.snapshot [] "c" d.c (explicit fk) 0 = some [] ↔
      d.snapshot.ForeignKeysValid := by
  rw [← checked_zero_iff d h, checked_count d h, diagnostics_eq d h]
  simp

end Silmaril.SQLite.Relational.ForeignKey.AnyToText
