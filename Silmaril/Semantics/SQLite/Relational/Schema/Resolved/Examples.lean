module

import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Thms
import Silmaril.Semantics.SQLite.Relational.SelectWhere.Thms

/-! Structural witnesses and counterexamples, using the existing SELECT-WHERE
expression language. Trigger steps in this fixture stand for SELECT expr. -/

namespace Silmaril.SQLite.Relational.Resolved

private def reads {α : Type} : SelectWhere.Expr α → List α
  | .lit _ => []
  | .col i => [i]
  | .not x | .typeof1 x | .length1 x => reads x
  | .eq x y | .and x y | .or x y | .ifnull2 x y => reads x ++ reads y

private abbrev sql : Language :=
  { expr := SelectWhere.Expr, inputs := reads, query := String × SelectWhere.SelectN,
    arity := fun q => q.2.projection.length, step := SelectWhere.Expr }

-- Declaration order id, size, label. Dependency order id, label, size.
private abbrev item : Table sql where
  name := "item"
  mode := .strict
  width := 3
  column := Vector.get #v[⟨"id", .strict .integer, none, false⟩,
    ⟨"size", .strict .int, none, false⟩, ⟨"label", .strict .text, none, false⟩]
  source := Vector.get #v[.supplied none, .generated .stored (.length1 (.col 2)),
    .generated .virtual (.typeof1 (.col 0))]
  layout := .alias 0 .autoincrement

private theorem itemWF : item.WF where
  names := by unfold Function.Injective; decide_cbv
  types := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨trivial, trivial, trivial⟩
  supplied := ⟨0, rfl⟩
  ranked := by
    refine ⟨Vector.get #v[0, 2, 1], ?_⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_⟩
    · exact .supplied _
    · exact .generated _ _ (by decide +kernel)
    · exact .generated _ _ (by decide +kernel)
  layout := Layout.Valid.alias _ _ rfl rfl

example : WellFounded item.depends := itemWF.wellFounded

-- Evaluation of one cell requires both a scalar profile and a row lookup.
example : (item.source 2).generation.map (fun g =>
    SelectWhere.Expr.eval SelectWhere.checkedReferenceProfile (fun _ => .integer 1) g.expression)
    = some (.ok (.text (.utf8 "integer"))) := rfl

private abbrev cycle : Table sql :=
  { item with
    source := Vector.get #v[.supplied none, .generated .stored (.col 2), .generated .virtual (.col 1)] }

example : ¬cycle.WF := by
  rintro ⟨_, _, _, ⟨rank, hr⟩, _⟩
  exact Nat.lt_asymm ((hr 1).decreases 2 (by decide)) ((hr 2).decreases 1 (by decide))

-- INT has integer affinity, but cannot alias the rowid.
private abbrev badAlias : Table sql :=
  { item with column := fun i =>
    if i = 0 then ⟨"id", .strict .int, none, false⟩ else item.column i }

example : ¬badAlias.WF := by
  intro h
  exact Bool.noConfusion (h.aliasInteger rfl).2

private abbrev badPK : Table sql :=
  { item with layout := .withoutRowid ⟨⟨2, "binary", .asc⟩, []⟩ }

example : ¬badPK.WF := by
  intro h
  have hs := h.withoutRowidSupplied rfl 2 (by decide)
  cases hs

-- Inline INTEGER PRIMARY KEY DESC has a separate index and a hidden rowid.
private abbrev descPK : ConstraintIndex 3 := ⟨0, ⟨⟨0, "binary", .desc⟩, []⟩⟩

example : (Layout.rowid (some descPK)).Valid item :=
  .indexed _ (by simp [ColumnKey.positions, Key.columns]; rfl) (fun _ _ => rfl)

private abbrev composite : ColumnKey 2 :=
  ⟨⟨0, "nocase", .desc⟩, [⟨1, "binary", .asc⟩]⟩

private abbrev pairTable : Table sql where
  name := "pair"
  mode := .dynamic
  width := 2
  column := Vector.get #v[
    ⟨"a", .dynamic (some "text") (Affinity.ofDeclaredType (some "text")), some "nocase", false⟩,
    ⟨"b", .dynamicAny, none, false⟩]
  source := fun _ => .supplied none
  layout := .withoutRowid composite
  uniqueKeys := [⟨1, ⟨⟨1, "binary", .asc⟩, []⟩⟩]

private theorem pairWF : pairTable.WF where
  names := by unfold Function.Injective; decide_cbv
  types := by rw [Fin.forall_fin_succ, Fin.forall_fin_one]; exact ⟨rfl, trivial⟩
  supplied := ⟨0, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied _⟩
  layout := .clustered _ (fun _ _ => rfl)

example : pairTable.primaryKey? = some composite := rfl
example : pairTable.entries.map (·.kind) = [.table .index, .constraintIndex] := rfl

example : pairTable.entries.map (·.name) = ["pair", "sqlite_autoindex_pair_" ++ toString 2] := rfl

private abbrev candidate : CreatedIndex sql 2 :=
  ⟨"idx", .unique, ⟨⟨.column 0, "nocase", .desc⟩, [⟨.column 1, "binary", .asc⟩]⟩, none⟩

example : (Index.created candidate).uniqueColumnKey? = some composite := rfl
example : (pairTable.indexDecl (.created candidate)).columns.head?.map (·.descending) = some true := rfl
example : (Index.created { candidate with uniqueness := .nonunique }).uniqueColumnKey? = none := rfl
example : (Index.created { candidate with predicate := some (.col 1) }).uniqueColumnKey? = none :=
  Index.partial_not_candidate _ _

private abbrev mixed : CreatedIndex sql 2 :=
  { candidate with terms :=
    ⟨candidate.terms.first, [⟨.expression (.length1 (.col 1)), "binary", .asc⟩]⟩ }

example : (Index.created mixed).uniqueColumnKey? = none := rfl
example : EntryKind.constraintIndex.fieldsFit (some 7) none = true := rfl
example : EntryKind.createdIndex.fieldsFit (some 7) none = false := rfl
example : (EntryKind.table .index).fieldsFit (some 1) (some "ddl") = false := rfl

private abbrev sizes : View sql where
  name := "sizes"
  query := ("item", SelectWhere.lift1N (width := 3)
    ⟨["size"], [.col 1], .lit (.integer 1)⟩)
  naming := .inferred
  output := [⟨"size", .known .integer, some "binary"⟩]

private theorem sizesWF : sizes.WF := ⟨by simp [OutputValid], rfl⟩

example : ¬({ sizes with output := sizes.output ++ sizes.output } : View sql).WF := by
  intro h
  exact (by decide : 2 ≠ 1) h.width

private abbrev relations : Relations sql where
  tables := [(item, .ordinary)]
  views := [sizes]

private abbrev tr : Trigger relations where
  name := "item"
  target := .insteadOf 0
  event := .update ["size"]
  guard := some (.not (.eq (.col (.updateOld, (0 : Fin 1))) (.col (.updateNew, (0 : Fin 1)))))
  first := .col (.updateNew, (0 : Fin 1))

-- Trigger names occupy a separate namespace.
private abbrev catalog : Schema sql := ⟨relations, [tr]⟩

example : catalog.WF where
  tables := by simpa [catalog, relations] using itemWF
  roles := by simp [catalog, relations, Role.nameValid]; decide_cbv
  createdNames := by simp [catalog, relations, item]
  views := by simp [sizesWF]; decide_cbv
  virtuals := by simp
  triggerNames := by simp [catalog]; decide_cbv
  names := by decide_cbv
  triggers := by decide_cbv

-- A view cannot use an ordinary table's name, even with different case.
private abbrev collision : Schema sql :=
  ⟨{ relations with views := [{ sizes with name := "ITEM" }] }, []⟩

example : ¬collision.WF := by
  intro h
  exact (by decide_cbv : ¬ (nameKey "sqlite_schema" :: nameKey "sqlite_master" ::
    collision.relations.entries.map (fun e => nameKey e.name)).Nodup) h.names

example : tr.target.timing = .insteadOf := rfl
example : EntryKind.view.fieldsFit (some 0) (some "ddl") = true := rfl
example : EntryKind.trigger.fieldsFit (some 7) (some "ddl") = false := rfl

private abbrev extension : Relations sql where
  virtuals := [⟨"doc", "custom", ["payload"], none⟩]
  tables := [({ pairTable with name := "doc_data" }, .shadow 0)]

example : extension.entries.map (·.kind.tree?) = [some .index, some .index, none] := rfl
example : (Role.internal (virtualCount := 0) .sequence).nameValid "sqlite_sequence" :=
  ⟨by decide_cbv, rfl⟩

end Silmaril.SQLite.Relational.Resolved
