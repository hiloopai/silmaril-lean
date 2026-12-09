module

import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs

/-! # Executable checks of the decompiler's input stage

Each input is a hand-assembled binary; the comments give its sections. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Input.Tests

meta section

open Silmaril.Wasm

/-- The outcome of `ofBytes`, without the proofs. -/
def classify (b : ByteArray) : String :=
  match ofBytes b with
  | .ok v => s!"ok funcs={v.module.funcs.length} types={v.module.types.length}"
  | .error (.undecodable _) => "undecodable"
  | .error .invalid => "invalid"

def header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Type section `[] → [i32]`, one function of that type. -/
def oneFunc (body : List UInt8) : ByteArray :=
  ⟨(header ++ [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7F] ++ [0x03, 0x02, 0x01, 0x00] ++
    [0x0A, (body.length + 4).toUInt8, 0x01, (body.length + 2).toUInt8, 0x00] ++ body ++
    [0x0B]).toArray⟩

-- The empty module.
#guard classify ⟨header.toArray⟩ == "ok funcs=0 types=0"
-- `i32.const 0`: valid.
#guard classify (oneFunc [0x41, 0x00]) == "ok funcs=1 types=1"
-- `i32.const 0` with a non-minimal LEB128 immediate: same module, still valid.
#guard classify (oneFunc [0x41, 0x80, 0x00]) == "ok funcs=1 types=1"
-- A custom section before the type section is checked and dropped.
#guard classify ⟨(header ++ [0x00, 0x03, 0x02, 0x68, 0x69]).toArray⟩ == "ok funcs=0 types=0"
-- `i32.add` on an empty stack: decodes, but is not valid.
#guard classify (oneFunc [0x6A]) == "invalid"
-- `i64.const 0` where `i32` is expected: not valid.
#guard classify (oneFunc [0x42, 0x00]) == "invalid"
-- Bad magic number.
#guard classify ⟨#[0x00, 0x61, 0x73, 0x6E, 0x01, 0x00, 0x00, 0x00]⟩ == "undecodable"
-- Truncated input.
#guard classify ⟨#[0x00, 0x61, 0x73]⟩ == "undecodable"
-- A custom section whose name runs past the section end.
#guard classify ⟨(header ++ [0x00, 0x01, 0x05, 0x68]).toArray⟩ == "undecodable"

-- `ofModule` on abstract syntax.
#guard (ofModule {}).toBool

/-- One function `[] → [i32]` with body `body`, as abstract syntax. -/
def oneFuncModule (body : Expr) : Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
    funcs := [Func.mk ⟨⟨0, by decide⟩⟩ [] body] }

#guard (ofModule (oneFuncModule [.intConst .i32 0])).toBool
#guard !(ofModule (oneFuncModule [.intBinOp .i32 .add])).toBool

end

end Silmaril.Wasm.Wax.Full.Decompile.Input.Tests
