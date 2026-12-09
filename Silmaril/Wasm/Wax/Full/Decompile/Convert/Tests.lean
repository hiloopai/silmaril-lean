module

import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Decompiler goldens (slice 1)

Each test decompiles a module built here and compares the rendered Wax with a golden text.
The same shapes are in `tests/wax-full/decompile/valid/*.wat`. There,
`tests/wax-full/decompile/roundtrip.py` compiles our output with the reference compiler and
checks that the result decodes to the original module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Convert.Tests

meta section

open Silmaril.Wasm

def i32 : Wasm.ValType := .num (.int .i32)
def i64 : Wasm.ValType := .num (.int .i64)
def f32 : Wasm.ValType := .num (.float .f32)

/-- One exported function `run` of type `params → results` with body `body`. -/
def oneFunc (params results : List Wasm.ValType) (body : Wasm.Expr) (locals : List Wasm.ValType := []) :
    Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨params, results⟩⟩]⟩]
    funcs := [Wasm.Func.mk ⟨⟨0, by decide⟩⟩ locals body]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

def text (m : Wasm.Module) : String :=
  match decompile m with
  | .ok ast => match Render.render ast with
    | .ok s => s
    | .error e => s!"render error: {e}"
  | .error (.outOfDomain w) => s!"out of domain: {w}"
  | .error (.input .invalid) => "invalid"
  | .error (.input (.undecodable _)) => "undecodable"

def g (x : Fin (2 ^ 32)) : Wasm.Instr := .localGet ⟨x⟩

-- Nested operands become one expression.
#guard text (oneFunc [i32, i32] [i32] [g 0, g 1, .intBinOp .i32 .add, g 0, .intBinOp .i32 .mul]) ==
  "type t_0 = fn(i32, i32) -> i32;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i32, x_1: i32) -> i32 {\n    (x_0 + x_1) * x_0;\n}\n"

-- A float literal under `-` is kept apart (a compiler would fold `-1.5` into a constant).
#guard text (oneFunc [] [f32] [.floatConst .f32 0x3FC00000#32, .floatUnOp .f32 .neg]) ==
  "type t_0 = fn() -> f32;\n#[export = \"run\"]\nfn f_0: t_0() -> f32 {\n    (0x1.800000p+0 : f32);\n    -_;\n}\n"

-- `i32.wrap_i64; i64.extend_i32_s` stays two instructions; `i64.extend32_s` is one.
#guard text (oneFunc [i64] [i64] [g 0, .convert .wrap, .convert (.extend .signed),
    .intUnOp .i64 (.extend .i32)]) ==
  "type t_0 = fn(i64) -> i64;\n#[export = \"run\"]\nfn f_0: t_0(x_0: i64) -> i64 {\n    x_0 as i32;\n    _ as i64_s;\n    _ as i32 as i64_s;\n}\n"

-- Locals are declared up front; a negative constant is `-n`; a statement between an operand
-- and its consumer leaves a hole.
#guard text (oneFunc [] [i32] [.intConst .i32 (BitVec.ofInt 32 (-5)), .localTee ⟨⟨0, by decide⟩⟩,
    .nop, .intConst .i32 7, .intBinOp .i32 .sub] [i32]) ==
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    let x_0: i32;\n    x_0 := -5;\n    nop;\n    _ - 7;\n}\n"

-- Float spellings are exact: subnormal, negative zero, infinity and NaN payloads.
#guard floatMagnitude 8 23 1 == "0x0.000002p-126"
#guard floatMagnitude 11 52 0 == "0x0p+0"
#guard floatMagnitude 8 23 0x7F800000 == "inf"
#guard floatMagnitude 8 23 0x7FC00001 == "nan:0x400001"
#guard floatMagnitude 11 52 0x3FF8000000000000 == "0x1.8000000000000p+0"
#guard floatMagnitude 11 52 0x7FEFFFFFFFFFFFFF == "0x1.fffffffffffffp+1023"

-- Out of domain: a typed `select`, and a data segment.
#guard text (oneFunc [i32] [i32] [g 0, g 0, g 0, .select (some [i32])]) ==
  "out of domain: typed select"
#guard text { oneFunc [] [] [] with
    memories := [⟨.i32, ⟨1, none⟩⟩], data := [⟨"hi".toUTF8, .passive⟩] } ==
  "out of domain: tables, data, element segments or tags"

-- Invalid input is rejected before conversion.
#guard text (oneFunc [] [i32] [.intBinOp .i32 .add]) == "invalid"

end

end Silmaril.Wasm.Wax.Full.Decompile.Convert.Tests
