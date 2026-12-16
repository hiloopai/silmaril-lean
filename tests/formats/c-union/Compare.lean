module
import Silmaril.Prelude.CUnion.Examples
meta import Silmaril.Prelude.CUnion.Examples
import Silmaril.Prelude.CReflect.Projection
meta import Silmaril.Prelude.CReflect.Projection

open Silmaril Silmaril.CUnion.Examples

private def check (expr : String) (expected : Nat) : IO Unit :=
  IO.println s!"_Static_assert({expr} == {expected}, \"{expr}\");"

private def record {n : Nat} (name : String) (l : CLayout.Layout n)
    (fields : Fin n → String) : IO Unit := do
  check s!"sizeof({name})" l.size
  check s!"_Alignof({name})" l.alignment
  for i in List.finRange n do
    check s!"__builtin_offsetof({name}, {fields i})" (l.offset i)

public def main (args : List String) : IO Unit := do
  let abi : ScalarABI.Target ← match args with
    | ["64"] => pure .x86_64SysV
    | ["32"] => pure .i386SysV
    | ["win"] => pure .win64
    | _ => throw (IO.userError "expected 64, 32 or win")
  IO.println "typedef union { long long integer; double real; } Number;"
  IO.println "typedef struct { unsigned count; void *data; } Bytes;"
  IO.println "typedef union { Number numeric; Bytes bytes; } Payload;"
  IO.println "typedef struct { unsigned short tag; Payload payload; } Cell;"
  IO.println "typedef struct { unsigned char flags; Cell cell; } Row;"
  record "Number" (Number.record.layout abi) ["integer", "real"].get
  record "Payload" (Cell.payload.layout abi) ["numeric", "bytes"].get
  record "Cell" (Cell.record.layout abi) ["tag", "payload"].get
  record "Row" (Row.record.layout abi) ["flags", "cell"].get
  let .record .struct packed 2 fields := Cell.payload.members 1
    | throw (IO.userError "expected two fields in the bytes arm")
  let bytes := (CLayout.aggregate .struct packed fun i => (fields i).field abi)
  record "Bytes" bytes ["count", "data"].get
  let data := (CReflect.bindingIn abi Cell).field (1 : Fin 2) (1 : Fin 2)
  check "__builtin_offsetof(Row, cell.payload.bytes.data)" ((Row.record.layout abi).offset 1 + data.offset)
  IO.println "int main(void) { int value = 42; Cell x = {7, {.bytes = {1, &value}}};"
  IO.println s!"  return x.tag != {Cell.tagValue 1} || x.payload.bytes.data != &value;"
  IO.println "}"
