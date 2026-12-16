module

import Silmaril.Prelude.ByteStruct.Reflection.Examples
import Silmaril.Prelude.CReflect.Projection
meta import Silmaril.Prelude.ByteStruct.Reflection.Examples
meta import Silmaril.Prelude.CReflect.Projection

open Silmaril CReflect ByteStruct.Reflection.Examples

public def main (args : List String) : IO Unit := do
  let abi : ScalarABI.Target ← match args with
    | ["64"] => pure .x86_64SysV
    | ["32"] => pure .i386SysV
    | ["win"] => pure .win64
    | _ => throw (IO.userError "expected 64, 32 or win")
  IO.println "typedef struct { unsigned char mode; void *data; } Callback;"
  IO.println "typedef struct __attribute__((packed)) { Callback callback; Callback *next;"
  IO.println "  void *slots[2]; void *unused[0]; unsigned long long pending; } Operations;"
  let check (e : String) (n : Nat) := IO.println s!"_Static_assert({e} == {n}, \"{e}\");"
  for (name, l) in [("Callback", layoutIn abi Callback), ("Operations", layoutIn abi Operations)] do
    check s!"sizeof({name})" l.size
    check s!"_Alignof({name})" l.align
  let inner := (bindingIn abi Callback).field (0 : Fin 1)
  let outer := (bindingIn abi Operations).field (0 : Fin 1)
  for i in List.finRange (StructLike.fields Callback).count do
    let name := (Callback.reflectedFields i).name
    check s!"__builtin_offsetof(Callback, {name})" (inner i).offset
  for i in List.finRange (StructLike.fields Operations).count do
    let name := (Operations.reflectedFields i).name
    check s!"__builtin_offsetof(Operations, {name})" (outer i).offset
  check "__builtin_offsetof(Operations, callback.data)"
    ((inner Callback.field.data).inside (outer Operations.field.callback)).offset
