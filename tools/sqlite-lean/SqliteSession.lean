module

import Lean.Data.Json
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs
import Silmaril.Numeric.Ieee754.Decimal
import SqliteSession.Input
import SqliteSession.LeafSnapshot
import SqliteSession.SnapshotFile

namespace SqliteSession

open Silmaril.Machine.SQLite.Session

private def jsonString (s : String) : String := (Lean.Json.str s).compress

-- Lean.Json's Float conversion rounds to six places and drops integral
-- decimals. Use the binary64 formatter for finite REAL cells to preserve
-- precision and distinguish 1.0 from 1. All strings use JSON escaping.
private def cell : Silmaril.Formats.Sqlite.Value → String
  | .null => "null"
  | .integer n => toString n.toInt
  | .real bits => Silmaril.Numeric.Ieee754.Decimal.repr bits
  | .text s => jsonString s
  | .blob bytes =>
    let hex := Silmaril.Formats.Csv.Typed.Codecs.Hex.encode bytes.toList
    (Lean.Json.mkObj [("blob", .str (String.ofList (hex.map fun b => Char.ofNat b.toNat)))]).compress

private def array (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def emit (sql kind detail : String) : IO Unit :=
  IO.println ("{\"sql\":" ++ jsonString sql ++ ",\"kind\":" ++ jsonString kind ++
    ",\"detail\":" ++ detail ++ "}")

private def report (sql : String) : Result → IO Unit
  | .schema => emit sql "ok" (jsonString "schema")
  | .changed n => emit sql "changed" (jsonString (toString n))
  | .rows columns rows =>
    emit sql "rows" ("{\"columns\":" ++ (Lean.toJson columns).compress ++
      ",\"rows\":" ++ array (rows.map fun row => array (row.map cell)) ++ "}")

/-- Stage a complete frame. Controls have no DDL/CRUD result. Snapshots
include schema and store. The connection's allocation floor survives rollback
so even a rolled-back CREATE cannot recycle a root. -/
private def prepare {σ : Type} (view : σ → Database)
    (stage : Savepoint.State σ → Database → Result → Except String σ)
    (s : Savepoint.State σ) (rootFloor : Nat) (frame : Frame) :
    Except String (Savepoint.Plan σ × Option Result) := do
  match ← frame.parseSession with
  | .inl cmd => return (← s.control cmd, none)
  | .inr stmt =>
    let db := view s.visible
    let (next, result) ← match stmt with
      | .create .. => execute { db with nextRoot := rootFloor } stmt
      | _ => execute db stmt
    match result with
    | .rows .. | .changed 0 => return (.local s, some result)
    | _ =>
      let candidate ← stage s next result
      return (Savepoint.resume s.committed (some candidate) s.stack, some result)

private def runBatch {σ : Type} (initial : σ) (view : σ → Database)
    (stage : Savepoint.State σ → Database → Result → Except String σ)
    (persist : σ → IO (Except String Unit)) : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  if input.contains '\x00' then throw (IO.userError "NUL in SQL input")
  let mut session : Savepoint.State σ := { committed := initial }
  let mut rootFloor := (view initial).nextRoot
  let mut failed := false
  for frame in frames input do
    let outcome ← match prepare view stage session rootFloor frame with
      | .error message => pure (.error message)
      | .ok (plan, result) => do
        let accepted ← plan.publish persist
        pure (accepted.map fun next => (next, result))
    match outcome with
    | .ok (next, result) =>
      session := next
      rootFloor := max rootFloor (view session.visible).nextRoot
      match result with
      | none => emit frame.sql "ok" (jsonString "transaction")
      | some r => report frame.sql r
    | .error message =>
      failed := true
      if frame.startsTrigger then
        emit frame.sql "error" (jsonString "triggers are unsupported, batch stopped")
        break
      emit frame.sql "error" (jsonString message)
  -- EOF and trigger stops discard pending work without a synthetic commit.
  if failed then throw (IO.userError "session completed with errors")

-- Keep the checked bytes with each pending snapshot so COMMIT and outer
-- RELEASE publish exactly the edits that survived rollback.
private structure Packed where
  leaf : LeafSnapshot
  bytes : ByteArray

private def Packed.start : Option ByteArray → Except String Packed
  | none => .ok ⟨{ db := {}, metadata := { changeCounter := 0, schemaCookie := 0 } }, .empty⟩
  | some bytes => do
    let leaf ← LeafSnapshot.decode ⟨bytes⟩
    -- The leaf codec also admits infinities, which cannot be JSON numbers.
    for t in leaf.db.tables do
      let some id := leaf.db.catalog.resolve 0 t.root | throw "unresolved table root"
      let some rows := leaf.db.store id | throw "missing table in store"
      for (_, row) in rows do
        for v in row do
          if let .real bits := v then
            unless (Float.ofBits bits).isFinite do throw "nonfinite REAL"
    return ⟨leaf, bytes⟩

private def Packed.stage (s : Savepoint.State Packed) (db : Database) (result : Result) :
    Except String Packed := do
  let prior := s.visible.leaf
  let cookie := prior.metadata.schemaCookie
  let metadata := { prior.metadata with
    changeCounter := s.committed.leaf.metadata.changeCounter + 1
    schemaCookie := if let .schema := result then cookie + 1 else cookie }
  let leaf := { prior with db, metadata }
  let bytes ← leaf.encode
  return ⟨leaf, bytes.data⟩

/-- A missing path starts with no tables and stays absent until publication.
File admission precedes stdin. The memory route bypasses the codec and I/O. -/
public def run (database : String) : IO Unit := do
  if database == ":memory:" then
    runBatch ({} : Database) id (fun _ db _ => .ok db) (fun _ => pure (.ok ()))
  else
    let (bytes, publish) ← SnapshotFile.connect ⟨database⟩
    let initial ← IO.ofExcept (Packed.start bytes)
    runBatch initial (·.leaf.db) Packed.stage fun candidate => do
      try
        publish candidate.bytes
        return .ok ()
      catch e =>
        return .error s!"publication failed: {e}"

end SqliteSession
