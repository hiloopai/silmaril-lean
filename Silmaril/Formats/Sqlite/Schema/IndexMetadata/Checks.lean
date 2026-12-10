module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Schema.IndexMetadata.Thms
import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Schema.IndexMetadata.Thms
meta import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Thms

/-! Stock 3.54.1 catalog and PRAGMA observations read by the existing
cursor. Fixture tables summaries and terms are only a transport for tests. -/

namespace Silmaril.Formats.Sqlite.Schema.IndexMetadata

open Silmaril.SQLite.Relational.Resolved

private abbrev Owner := Table LeafCatalog.language
private def file : Bytes := ⟨include_bytes "data/indexes.db"⟩

-- Only a complete scan within this fixture bound yields rows.
private def rows? (image : File.Image) (root : Nat) : Option (List (List Value)) := do
  let mut cursor ← (BTree.Rowid.openCursor image root).toOption
  let mut rows := []
  for _ in [:32] do
    let some (_, record, next) ← cursor.next.toOption | return rows.reverse
    let fields ← record.values? image.header.encoding
    rows := fields.toList :: rows
    cursor := next
  none

private def fixture? : Option (Owner × List Observation) := do
  let image ← File.parse? file
  guard (image.header.pageSize == 1024)
  let catalog ← rows? image 1
  let table := fun (name : String) => do
    let [row] := catalog.filter fun r => r[0]? == some (.text "table") &&
      r[1]? == some (.text name) | none
    Integrity.SchemaRow.ofRecord? row
  let events ← LeafCatalog.bind? (← table "events")
  let summaries ← rows? image (← table "summaries").rootPage
  let terms ← rows? image (← table "terms").rootPage
  let indexes := catalog.filter fun r => r[0]? == some (.text "index")
  let observations ← indexes.mapM fun row => do
    let [summary] := summaries.filter fun r => r[1]? == row[1]? | none
    return Observation.mk row summary (terms.filter fun r => r[0]? == row[1]?)
  return (events.val.table, observations)

-- For legacy and clustered only, supply the independently known owner
-- columns and layout. No claim that the packed dialect parses their DDL.
private def legacy : Owner where
  name := "legacy"
  mode := .dynamic
  width := 2
  column := Vector.get #v[⟨"word", .dynamic (some "TEXT") .text, some "NOCASE", false⟩,
    ⟨"seq", .dynamic (some "INT") .integer, none, false⟩]
  source _ := .supplied none
  layout := .rowid none

private def clustered : Owner where
  name := "clustered"
  mode := .dynamic
  width := 2
  column := Vector.get #v[⟨"a", .dynamic (some "TEXT") .text, none, false⟩,
    ⟨"b", .dynamic (some "INT") .integer, none, false⟩]
  source _ := .supplied none
  layout := .withoutRowid ⟨⟨0, "BINARY", .asc⟩, [⟨1, "BINARY", .asc⟩]⟩

private def check (name : String) (test : Owner → Observation → Bool) : Bool :=
  fixture?.any fun (events, observations) =>
    (observations.find? fun obs => obs.catalog[1]? == some (.text name)).any (test events)

private def keys {t : Owner} {obs : Observation} (b : Binding t obs) :
    List (Nat × String × Direction) :=
  b.key.columns.map fun k => (k.value.val, k.collation, k.direction)

#guard fixture?.any fun (t, os) => t.name == "events" && os.length == 6
#guard check "by_label" fun t obs => (resolve? t obs).any fun b =>
  b.root == 3 && b.origin.uniqueness == .unique && b.index.entryKind == .createdIndex &&
  keys b == [(1, "NOCASE", .desc), (2, "BINARY", .asc)] &&
  b.origin.sql? == some "CREATE UNIQUE INDEX by_label ON events(label COLLATE NOCASE DESC, rank ASC)"

#guard check "by_rank" fun t obs => (resolve? t obs).any fun b =>
  !(t.indexDecl b.index).unique &&
  keys b == [(2, "BINARY", .desc), (1, "RTRIM", .asc), (2, "BINARY", .asc)]

#guard check "sqlite_autoindex_legacy_1" fun _ obs => (resolve? legacy obs).any fun b =>
  b.origin == .automaticUnique 0 && b.root == 8 && obs.catalog[4]? == some .null &&
  keys b == [(1, "BINARY", .desc), (0, "NOCASE", .asc)]

#guard check "folded" fun t obs => (resolve? t obs).isNone
#guard check "positive" fun t obs => (resolve? t obs).isNone
#guard check "other" fun _ obs => (resolve? clustered obs).isNone

-- No prefix-only or owner-independent admission. Check the original
-- fields even when candidate extraction could ignore a discrepancy.
#guard check "by_label" fun t obs =>
  (resolve? legacy obs).isNone &&
  (resolve? t { obs with terms := obs.terms.dropLast }).isNone &&
  (resolve? t { obs with terms := obs.terms.reverse }).isNone &&
  (resolve? t { obs with catalog := obs.catalog.set 3 (.integer 1) }).isNone &&
  (resolve? t { obs with catalog := obs.catalog.set 4 .null }).isNone &&
  (resolve? t { obs with summary := obs.summary.set 2 (.integer 2) }).isNone

#guard check "by_rank" fun t obs =>
  let first := obs.terms.headD []
  (resolve? t { obs with terms := obs.terms.set 0 (first.set 1 (.integer 1)) }).isNone &&
  (resolve? t { obs with terms := obs.terms.set 0 (first.set 2 (.integer 3)) }).isNone &&
  (resolve? t { obs with terms := obs.terms.set 0 (first.set 3 (.text "ID")) }).isNone &&
  (resolve? t { obs with terms := obs.terms.set 0 (first.set 4 (.integer 2)) }).isNone

#guard check "sqlite_autoindex_legacy_1" fun _ obs =>
  (resolve? legacy { obs with catalog := obs.catalog.set 4 (.text "") }).isNone &&
  (resolve? legacy { obs with summary := obs.summary.set 3 (.text "pk") }).isNone

-- A plausible ordinal does not excuse a mismatched autoindex owner.
#guard check "sqlite_autoindex_legacy_1" fun _ obs =>
  let forged := Value.text "sqlite_autoindex_other_1"
  (resolve? legacy
    { catalog := obs.catalog.set 1 forged
      summary := obs.summary.set 1 forged
      terms := obs.terms.map fun r => r.set 0 forged }).isNone

end Silmaril.Formats.Sqlite.Schema.IndexMetadata
