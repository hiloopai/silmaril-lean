module

import Lean
import Silmaril.Formats.Sqlite.DateTime.Pure.Defs
meta import Silmaril.Formats.Sqlite.DateTime.Pure.Defs

open Lean
open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Formats.Sqlite.DateTime.Pure
open Silmaril.SQLite.Relational (SqlValue)

private structure Argument where
  tag : String
  bytes : Array Nat
  integer : Int
  bits : Nat
  deriving FromJson

private def Argument.toSql (arg : Argument) : Except String SqlValue :=
  let bytes : ByteArray := ⟨arg.bytes.map Nat.toUInt8⟩
  match arg.tag with
  | "null" => .ok .null
  | "int" => .ok (.integer (Int64.ofInt arg.integer))
  | "real" => .ok (.ofRealBits arg.bits.toUInt64)
  | "text" => .ok (.text ⟨.utf8, bytes⟩)
  | "utf16le" => .ok (.text ⟨.utf16le, bytes⟩)
  | "utf16be" => .ok (.text ⟨.utf16be, bytes⟩)
  | "blob" => .ok (.blob bytes)
  | tag => .error s!"unknown argument tag {tag}"

private structure Case where
  op : String
  args : List Argument
  fnLimit : Nat
  length : Nat
  deriving FromJson

private def function (name : String) : Except String Function :=
  match name with
  | "date" => .ok .date
  | "time" => .ok .time
  | "datetime" => .ok .datetime
  | "julianday" => .ok .julianday
  | "unixepoch" => .ok .unixepoch
  | "strftime" => .ok .strftime
  | "timediff" => .ok .timediff
  | _ => .error s!"unknown function {name}"

private def sqlObservation : SqlValue → Json
  | .null => toJson (#["null"] : Array String)
  | .integer i => .arr #[.str "int", toJson i.toInt]
  | .real r => .arr #[.str "real", toJson r.bits.toNat]
  | .text text => .arr #[.str "text", toJson (text.bytes.data.map UInt8.toNat)]
  | .blob bytes => .arr #[.str "blob", toJson (bytes.data.map UInt8.toNat)]

private def observe (c : Case) : Except String Json := do
  let args ← c.args.mapM Argument.toSql
  if c.op == "atof" then
    let some bytes := args.head?.bind materializeText | throw "atof requires bytes"
    return sqlObservation ((Number.parseDecimal (Internal.cString bytes)).elim .null
      (fun r => SqlValue.ofRealBits r.toBits))
  if c.op == "stringify" then
    return sqlObservation ((args.head?.bind materializeText).elim .null
      (fun bytes => .text ⟨.utf8, bytes⟩))
  let fn ← function c.op
  let limits : Limits := ⟨c.fnLimit, c.length⟩
  match admit limits fn args.length with
  | .error (.wrongArity ..) => return toJson (#["prepare", "wrongArity"] : Array String)
  | .error (.tooManyArguments ..) => return toJson (#["prepare", "tooManyArguments"] : Array String)
  | .ok () => pure ()
  return match Pure.eval limits fn args with
  | .value value => sqlObservation value
  | .sqlError (.runtime code message) => .arr #[.str "step", toJson code, .str message]
  | .sqlError (.wrongArity ..) => toJson (#["prepare", "wrongArity"] : Array String)
  | .unsupported reason => .arr #[.str "unsupported", .str (reprStr reason)]

public def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= fromJson? >>= observe with
    | .ok result => output.putStrLn result.compress
    | .error err => throw (IO.userError err)
