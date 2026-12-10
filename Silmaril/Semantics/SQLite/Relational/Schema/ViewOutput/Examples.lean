module

import Silmaril.Semantics.SQLite.Relational.Schema.ViewOutput.Thms

/-! Structural witnesses for views.sql and refusal of stale or ambiguous names. -/

namespace Silmaril.SQLite.Relational.Resolved.ViewOutput

private abbrev lang := language SelectWhere.Expr

private abbrev stock : Table lang where
  name := "stock"
  mode := .strict
  width := 2
  column := Vector.get #v[⟨"label", .strict .text, some "nocase", false⟩,
    ⟨"qty", .strict .int, none, false⟩]
  source _ := .supplied none
  layout := .rowid none

private theorem stockWF : stock.WF where
  names := by unfold Function.Injective; decide +kernel
  types := by rw [Fin.forall_fin_succ, Fin.forall_fin_one]; exact ⟨trivial, trivial⟩
  supplied := ⟨0, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied none⟩
  layout := .hidden

private abbrev rs : Relations lang := { tables := [(stock, .ordinary)] }

private theorem initial : (Schema.mk rs []).WF where
  tables := by simpa [rs] using stockWF
  roles := by simp [rs, Role.nameValid]; decide_cbv
  createdNames := by simp [rs, stock]
  views := by simp
  virtuals := by simp
  names := by decide_cbv
  triggerNames := by simp
  triggers := by simp

private abbrev summary : SelectWhere.Select1 2 where
  labels := ["len", "raw", "q"]
  projection := [.length1 (.col 0), .col 0, .col 1]
  predicate := .eq (.col 1) (.lit (.integer 2))

private abbrev sized : ViewDecl Query :=
  ⟨["n", "item", "total"], ⟨"STOCK", ["LABEL", "qty"], summary⟩⟩

private theorem ok : Admitted rs 0 "sized" sized := by decide +kernel

example : resolve? rs 0 "sized" sized = some ok.view :=
  (resolve?_eq_some_iff _).2 ⟨ok, rfl⟩

example : (Schema.mk ok.relations []).WF := ok.schemaWF initial
example : ok.view.query = sized.definition ∧ ok.view.naming = .declared := ⟨rfl, rfl⟩
example : ok.view.output =
    [⟨"n", .absent, none⟩, ⟨"item", .known .text, some "nocase"⟩,
      ⟨"total", .known .integer, some "binary"⟩] := rfl

private abbrev inferred : ViewDecl Query := { sized with columns := [] }
private theorem okLabels : Admitted rs 0 "labeled" inferred := by decide +kernel

example : okLabels.view.naming = .inferred ∧
    okLabels.view.output.map OutputColumn.name = summary.labels := ⟨rfl, okLabels.outputNames⟩

-- An INSTEAD OF INSERT target sees the view's three outputs, not the two inputs.
private abbrev tr : Trigger ok.relations where
  name := "see_total"
  target := ok.target
  event := .insert
  first := .col (.insertNew, (2 : Fin 3))

example : tr.target.name = "sized" ∧ tr.target.width = 3 := ⟨rfl, rfl⟩
example : (Schema.mk ok.relations [tr]).entries =
    [⟨.table .table, "stock", "stock"⟩, ⟨.view, "sized", "sized"⟩,
      ⟨.trigger, "see_total", "sized"⟩] := rfl

example (t : Target ok.relations) (h : nameKey t.name = nameKey "sized") :
    t.timing ≠ .before := by rw [ok.onlyInsteadOf t h]; decide

example : toDecl okLabels.view = inferred := okLabels.roundtrip
example : toDecl ok.view = sized := ok.roundtrip

-- Equal widths alone cannot justify a binding.
example : resolve? rs 0 "v" { sized with definition := ⟨"stock", ["qty", "label"], summary⟩ } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? rs 0 "v" { sized with definition := { sized.definition with source := "other" } } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? rs 0 "StOcK" sized = none := resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? rs 0 "sqlite_v" sized = none := resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? rs 0 "short" { sized with columns := ["n"] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? rs 0 "dup" { sized with columns := ["n", "N", "q"] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? rs 0 "boolName" { sized with columns := ["n", "TRUE", "q"] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)

example : affinity .dynamicAny = .numeric ∧ affinity (.strict .any) = .blob := ⟨rfl, rfl⟩

end Silmaril.SQLite.Relational.Resolved.ViewOutput
