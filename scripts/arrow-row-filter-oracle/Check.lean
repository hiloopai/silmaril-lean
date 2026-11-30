module

import Silmaril.Formats.Arrow.RowFilter.Ipc
meta import Silmaril.Formats.Arrow.RowFilter.Ipc

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.RowFilter

private def column (fields : List Field) (ordinal : Nat) (kind : FieldType) :
    Except Error (Column (Ipc.schema fields) kind) :=
  if inRange : ordinal < fields.length then
    let i : Fin fields.length := ⟨ordinal, inRange⟩
    if typed : fields[i].type = kind then .ok ⟨i, typed⟩
    else .error (.malformed .batchLayout)
  else .error (.malformed .batchLayout)

private def signed (fields : List Field) : Except Error (Predicate (Ipc.schema fields)) := do
  return .int32Lt (← column fields 0 .int32) 0

private def text (fields : List Field) : Except Error (Predicate (Ipc.schema fields)) := do
  return .utf8Eq (← column fields 1 .utf8) ""

private def nullKey (fields : List Field) : Except Error (Predicate (Ipc.schema fields)) := do
  return .isNull (← column fields 0 .int32).val

private def load (path : System.FilePath) : IO KBytes := do
  let bytes ← IO.FS.readBinFile path
  return KBytes.ofChunks 1 bytes.size (bytes.data.toList.map UInt8.toNat)

private def write (path : System.FilePath) (result : Except Error KBytes) : IO Unit :=
  match result with
  | .ok wire => IO.FS.writeBinFile path wire.toByteArray
  | .error cause => throw (IO.userError s!"{path}: {repr cause}")

private def expectError (label : String) (result : Except Error KBytes) (expected : Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error cause => unless cause == expected do
      throw (IO.userError s!"{label}: got {repr cause}, expected {repr expected}")

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let path := System.FilePath.mk root
  let input ← load (path / "mixed.arrows")
  let rejectAll := fun _ => .ok (.constant none)
  write (path / "signed.lean.arrows") (Ipc.filter {} {} input signed)
  write (path / "text.lean.arrows") (Ipc.filter {} {} input text)
  write (path / "null.lean.arrows") (Ipc.filter {} {} input nullKey)
  write (path / "unknown.lean.arrows") (Ipc.filter {} { totalRows := 0 } input rejectAll)
  let schemaOnly ← load (path / "schema-only.arrows")
  write (path / "schema-only.lean.arrows") (Ipc.filter {} {} schemaOnly signed)
  let zeroWidth ← load (path / "zero-width.arrows")
  write (path / "zero-width.lean.arrows")
    (Ipc.filter {} {} zeroWidth (fun _ => .ok (.constant (some true))))
  expectError "missing EOS" (Ipc.filter {} {} (input.slice 0 (input.len - 8)) rejectAll)
    (.malformed .truncated)
  expectError "late truncated record" (Ipc.filter {} {} (input.slice 0 (input.len - 16)) rejectAll)
    (.malformed .truncated)
  expectError "trailing bytes" (Ipc.filter {} {} (input ++ KBytes.leaf 1 0) rejectAll)
    (.malformed .trailingBytes)
  expectError "input row budget" (Ipc.filter { totalRows := 0 } {} input rejectAll)
    (.limit .totalRows)
  expectError "output row budget" (Ipc.filter {} { totalRows := 0 } input signed)
    (.limit .totalRows)
  expectError "out of range" (Ipc.filter {} {} zeroWidth signed) (.malformed .batchLayout)
  expectError "wrong type" (Ipc.filter {} {} input (fun fields => do
    return .utf8Eq (← column fields 0 .utf8) "")) (.malformed .batchLayout)
  let int64 ← load (path / "int64.arrows")
  expectError "unsupported Int64" (Ipc.filter {} {} int64 rejectAll) (.unsupported .fieldInteger)
  IO.println "Checked six Arrow outputs and eight typed refusals."
