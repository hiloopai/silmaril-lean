module

import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs
import Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Defs
meta import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs
meta import Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Defs

namespace Silmaril.Formats.Sqlite.File.LeafCatalog

private def sample : Integrity.SchemaRow := ⟨"table", "sample", "sample", 2, IntTable.schemaSql⟩

private def typed : Integrity.SchemaRow :=
  ⟨"table", "typed", "typed", 3,
    "CREATE TABLE \"typed\"(\"t\" TEXT, \"id\" INTEGER PRIMARY KEY, \"r\" REAL, \"b\" BLOB) STRICT"⟩

private def loose : Integrity.SchemaRow :=
  ⟨"table", "loose", "loose", 4, "CREATE TABLE \"loose\"(\"v\" ANY) STRICT"⟩

private def table (entries : List (Int × List Value)) : Vdbe.Table :=
  BTree.Query.ReadModel.ofList entries

private def fixture : Snapshot := {
  tables := [
    (sample, table [(Int64.minValue.toInt, [.integer Int64.minValue, .integer Int64.maxValue])]),
    (typed, table [
      (-1, [.text "λ\x00🙂", .integer (-1), .real 0x3ff8000000000000, .blob (.ofList [0, 255])]),
      (Int64.maxValue.toInt, [.null, .integer Int64.maxValue, .real 0x4000000000000000, .null])]),
    (loose, table [(0, [.text "000123"]), (128, [.integer (-129)]), (129, [.null])])],
  metadata := { schemaCookie := 3, userVersion := 7, applicationId := 1234 } }

private def reopened? (s : Snapshot) := (encode s).toOption.bind open?

#guard (encode fixture).toOption.map Bytes.length == some 2048
#guard (reopened? fixture).any fun s =>
  s.metadata == fixture.metadata && (s.tables.map Prod.fst == [sample, typed, loose]) &&
  (s.database 0 4).bind (fun t => t.get 0) == some [.text "000123"] &&
  (s.database 1 2).isNone && (s.database 0 1).isNone
#guard (encode {}).toOption.map Bytes.length == some 512
#guard (reopened? { tables := [(sample, table [])] }).isSome

-- The fixed writer and reader interoperate with this codec in both directions.
#guard (do
  let s ← (WriteProfile.Snapshot.empty.insert (-1) 42).toOption
  let bytes ← (WriteProfile.Image.Checked.encode s.snapshot).toOption
  let decoded ← open? bytes
  let rewritten ← (encode decoded).toOption
  return (← TableLeaf.open? rewritten).entries) == some [(-1, [.integer (-1), .integer 42])]

-- Serial codes at every width transition and both sizes of header varint.
#guard ([-129, -128, 0, 1, 127, 128, 32768, 8388608, 2147483648, 140737488355328] :
  List Int64).map Record.Write.integerCode == [2, 1, 8, 9, 1, 2, 3, 4, 5, 6]
#guard [126, 127, 475].all fun n =>
  let values := List.replicate n Value.null
  ((Record.Write.local? values).bind fun b => Record.decode? .utf8 (.ofList b)) == some values.toArray
#guard (Record.Write.local? [.blob (.ofList (List.replicate 474 0))]).map List.length == some 477
#guard (Record.Write.local? [.blob (.ofList (List.replicate 475 0))]).isNone

#guard (schema? "sqlite_x" 2 [⟨"i", .int, false, false⟩]).isNone
#guard (schema? "x" 2 [⟨"i", .int, false, true⟩]).isNone
#guard (schema? "x" 2 [⟨"a", .any, false, false⟩, ⟨"A", .any, false, false⟩]).isNone
#guard (columns? { loose with sql := "CREATE TABLE \"loose\"(\"v\" ANY UNIQUE) STRICT" }).isNone
#guard (columns? { typed with name := "other", tableName := "other" }).isNone
#guard (encode { tables := [(typed, table [])] }).toOption.isNone
#guard (encode { tables := [(sample, table []), (sample, table [])] }).toOption.isNone
#guard (checkCatalog [sample, { typed with name := "Sample" }]).toOption.isNone
#guard (match (do
    let tables ← (List.range 10).mapM fun i => do
      let row ← schema? ("items" ++ toString i) (i + 2) [⟨"v", .any, false, false⟩]
      return (row, table [])
    return encode { tables } : Option (Except Error Bytes)) with
  | some (.error (.capacity 1 .pageFull)) => true
  | _ => false)

private def rejects (rows : List (Int × List Value)) (expected : Error) : Bool :=
  match encode { tables := [(sample, table rows)] } with
  | .error err => err == expected
  | .ok _ => false

#guard rejects [(1, [.null, .integer 9])] (.record 2 1)
#guard rejects [(1, [.integer 2, .integer 9])] (.record 2 1)
#guard rejects [(1, [.integer 1, .null])] (.record 2 1)
#guard rejects [(1, [.integer 1, .text "9"])] (.record 2 1)
#guard rejects [(1, [.integer 1])] (.record 2 1)
#guard rejects [(2^63, [.integer Int64.minValue, .integer 9])] (.record 2 (2^63))
#guard rejects [(1, []), (1, [])] (.order 2)
#guard rejects [(1, []), (-1, [])] (.order 2)
#guard rejects ((List.range 70).map fun n =>
  (Int.ofNat n, [.integer (Int64.ofNat n), .integer 42])) (.capacity 2 .pageFull)
#guard !(Column.accepts ⟨"v", .any, false, false⟩ (.real 0x7ff8000000000000))

-- Compact REAL storage is specific to REAL declarations. Never lose the sign
-- of negative zero or the original storage class in an ANY column.
private def realCol : Column := ⟨"r", .real, false, false⟩
#guard realCol.write? 0 (.real 0x3ff0000000000000) == some (.integer 1)
#guard realCol.read? 0 (.integer 1) == some (.real 0x3ff0000000000000)
#guard realCol.write? 0 (.real 0x8000000000000000) == some (.real 0x8000000000000000)
#guard (Column.write? { realCol with type := .any } 0 (.real 0)) == some (.real 0)

-- An otherwise valid sample leaf cannot smuggle values in the alias slot,
-- omit a column or bypass the payload's NOT NULL constraint.
private def rejectsDiskRow (values : List Value) : Bool :=
  let image? : Option Bytes := do
    let first ← WriteProfile.Image.cataloguePage.toOption
    let payload ← Record.Write.local? values
    let page ← (BTree.LeafWrite.encode [] [⟨1, payload⟩]).toOption
    return .ofList (first ++ page)
  image?.any fun b =>
    match decode b with
    | .error (.record 2 1) => true
    | _ => false

#guard rejectsDiskRow [.integer 1, .integer 42]
#guard rejectsDiskRow [.null]
#guard rejectsDiskRow [.null, .null]

-- Corrupt real image bytes. Even a valid table leaf is rejected if unowned.
private def rejectedAfter (f : List UInt8 → List UInt8) : Bool :=
  (encode fixture).toOption.any fun b => (open? (.ofList (f b.toList))).isNone

#guard rejectedAfter (·.set 18 2)                   -- WAL
#guard rejectedAfter (·.set 95 2)                   -- stale counter
#guard rejectedAfter (·.set 51 1)                   -- unrepresented cache size
#guard rejectedAfter (·.set 512 5)                  -- interior root
#guard rejectedAfter (·.set 519 1)                  -- fragment
#guard rejectedAfter fun b => b.take 2047
#guard rejectedAfter fun b => b ++ b.drop 1536
#guard rejectedAfter fun b => (b.set 31 5) ++ b.drop 1536

end Silmaril.Formats.Sqlite.File.LeafCatalog
