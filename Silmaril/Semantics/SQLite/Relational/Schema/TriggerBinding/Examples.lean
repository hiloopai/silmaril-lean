module

import Silmaril.Semantics.SQLite.Relational.Schema.TriggerBinding.Thms
import Silmaril.Semantics.SQLite.Relational.Schema.ViewOutput.Thms

/-! Positional witnesses for triggers.sql. No trigger execution is assumed. -/

namespace Silmaril.SQLite.Relational.Resolved.TriggerBinding

open SelectWhere (Expr)
open Substitution (ColumnRef)

private abbrev counter : Table language where
  name := "counter"
  mode := .strict
  width := 2
  column i := ⟨Vector.get #v["a", "b"] i, .strict .int, none, false⟩
  source _ := .supplied none
  layout := .rowid none

private abbrev s : Schema language := ⟨{ tables := [(counter, .ordinary)] }, []⟩

private theorem counterWF : counter.WF where
  names := by unfold Function.Injective; decide +kernel
  types := fun _ => trivial
  supplied := ⟨0, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied none⟩
  layout := .hidden

private theorem initial : s.WF where
  tables := by simpa [s] using counterWF
  roles := by simp [s, Role.nameValid]; decide_cbv
  createdNames := by simp [s, counter]
  views := by simp
  virtuals := by simp
  names := by decide_cbv
  triggerNames := by simp
  triggers := by simp

private abbrev after : Target s.relations := .after 0
private abbrev col (q c : String) : Expr ColumnRef := .col ⟨some q, c⟩

private abbrev mixed : Declaration where
  target := "COUNTER"
  timing := .after
  event := .update ["ghost", "A", "a"]
  guard := some (.not (.eq (col "oLd" "a") (col "NEW" "A")))
  body := [col "OLD" "a", col "NEW" "a"]

private theorem ok : Admitted s after "mixed" mixed := by decide +kernel

example : resolve? s after "mixed" mixed = some ok.trigger :=
  (resolve?_eq_some_iff _).2 ⟨ok, rfl⟩

example : (⟨.trigger, "mixed", "counter"⟩ : Entry) ∈ ok.schema.entries := ok.entry.1
example : ok.trigger.target.name ≠ mixed.target := by decide +kernel
example : ok.trigger.event = .update ["ghost", "A", "a"] := rfl
example : ok.trigger.guard =
    some (.not (.eq (.col (.updateOld, (0 : Fin 2))) (.col (.updateNew, (0 : Fin 2))))) := rfl
example : ok.trigger.first :: ok.trigger.rest =
    [.col (.updateOld, (0 : Fin 2)), .col (.updateNew, (0 : Fin 2))] := rfl
example : updateOf after ["ghost", "A", "a"] =
    [("ghost", none), ("A", some (0 : Fin 2)), ("a", some (0 : Fin 2))] := rfl

example : Overlap after ["ghost", "A", "a"] [(0 : Fin 2)] := by decide +kernel
example : ¬Overlap after ["ghost", "A", "a"] [(1 : Fin 2)] := by decide +kernel
example (xs : List (Fin after.width)) : Overlap after [] xs := .inl rfl
example (xs : List (Fin after.width)) : ¬Overlap after ["ghost"] xs :=
  unknown_only after (by decide) (by simp; rfl) xs

private abbrev dormant : Declaration :=
  { mixed with event := .update ["ghost"], guard := none, body := [col "NEW" "b"] }
private abbrev second : Target ok.schema.relations := after
private theorem both : Admitted ok.schema second "dormant" dormant := by decide +kernel

example : both.schema.WF := both.schemaWF (ok.schemaWF initial)
example : resolve? ok.schema second "MIXED" dormant = none := resolve?_eq_none_iff.mpr (by decide +kernel)

-- Implicit rowid is outside the named-position scope.
example : lookup? after "rowid" = none := rfl

-- A previously unmatched OF name becomes a real match after ADD COLUMN.
private abbrev extended : Table language where
  name := "counter"
  mode := .strict
  width := 3
  column i := ⟨Vector.get #v["a", "b", "ghost"] i, .strict .int, none, false⟩
  source _ := .supplied none
  layout := .rowid none

private abbrev later : Target ({ tables := [(extended, .ordinary)] } : Relations language) := .after 0
example : Overlap later ["ghost"] [(2 : Fin 3)] := by decide +kernel

private abbrev ins : Declaration := ⟨"counter", .after, .insert, none, [col "NEW" "a"]⟩
private abbrev del : Declaration := ⟨"counter", .after, .delete, none, [col "OLD" "b"]⟩

example : Admitted s after "ins" ins := by decide +kernel
example : Admitted s after "del" del := by decide +kernel
example : resolve? s after "bad_insert" { ins with body := [col "OLD" "a"] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? s after "bad_delete" { del with guard := some (col "NEW" "a") } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)

-- Even a potentially skipped operand of a later step must bind.
example : resolve? s after "bad_read" { dormant with
    event := .update ["a"]
    body := [col "NEW" "b", .ifnull2 (.lit (.integer 1)) (col "NEW" "missing")] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? s after "empty" { ins with body := [] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? s after "wrong_target" { ins with target := "other" } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : bind? after .insert ⟨none, "a"⟩ = none := rfl

-- Bind NEW to a checked view output, not to its underlying table column.
private abbrev viewDecl : ViewDecl ViewOutput.Query :=
  ⟨["total"], ⟨"counter", ["a", "b"], ⟨["b"], [.col 1], .lit (.integer 1)⟩⟩⟩

private theorem v : ViewOutput.Admitted s.relations 0 "v" viewDecl := by decide +kernel
private abbrev vs : Schema language := ⟨v.relations, []⟩
private abbrev see : Declaration := ⟨"v", .insteadOf, .insert, none, [col "NEW" "total"]⟩
private theorem sees : Admitted vs v.target "see" see := by decide +kernel

example : sees.trigger.first = .col (.insertNew, (0 : Fin 1)) := rfl
example : sees.schema.WF := sees.schemaWF (v.schemaWF initial)
example : resolve? vs v.target "bad_name" { see with body := [col "NEW" "b"] } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)
example : resolve? vs v.target "bad_time" { see with timing := .before } = none :=
  resolve?_eq_none_iff.mpr (by decide +kernel)

end Silmaril.SQLite.Relational.Resolved.TriggerBinding
