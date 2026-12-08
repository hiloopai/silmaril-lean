module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Defined plain memories: decompile, render and round trip

Production `Convert.decompile` writes a defined memory as `memory m_i: at [min]` or
`memory m_i: at [min, max]` (`Convert.memField`), with its exports as attributes, and places
memories after imports and before globals and functions. These samples check that slice:

* **Exact text.** For `memRun` (one memory, one function) and `twoMems` (an `i32` and an `i64`
  memory, with exports in memory order), production `decompile` then `render` gives the exact
  text shown (`#guard`).
* **Round trip, evaluated.** Production `RoundTrip.pipeline` (decompile, render, parse,
  `compileCore`) maps each accepted sample `m` to a module `w` with `Bridge.moduleEq w m`, which
  compares every field, including function types, locals and bodies, and the start function
  (`Bridge.moduleEq_iff`: it holds iff `w = m`). Checked by `#guard` (compiled evaluation, not a
  kernel proof: the parser and lowering do not reduce in the kernel). This
  covers no maximum, both address widths, and the largest valid limits (`i32 [65536, 65536]`,
  `i64 [0, 2^48]`).
* **Export order.** Recompilation lists exports field by field: imported functions and globals,
  then memories, then defined globals and functions. So `[mem, run]` is accepted and
  `[run, mem]` is rejected by the existing export-order check. `importMix` exports an imported
  function, then one memory twice, then a defined function, and round-trips in both name orders
  for the memory; a memory export before the import export is rejected;
  normalization (`withFieldOrderExports`) moves the memory export first, giving `memRun`, which
  round-trips. The rejection and the normal form are kernel-checked (`kernel_rfl`). No exact-order preservation is claimed.
* **Size guards.** Limits beyond `2^16` pages (`i32`) or `2^48` pages (`i64`), or with
  `min > max`, are rejected as invalid input, before conversion; the compiler would reject the
  same text.
* **Instructions.** `memory.size` and `memory.grow` are checked through rendered source and
  the Wax writer's plain-layout bytes, including a nested call and a stack hole.
* **Unsupported controls.** Memory imports, data segments and `memory.fill` are rejected
  (`outOfDomain`).

The Core memory type has only an address width and limits: there is no shared flag or custom page
size to render. Nothing here claims full memory support. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.MemoryTests

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile

def fnTy : Wasm.RecType := ⟨[⟨true, [], .func ⟨[], []⟩⟩]⟩

/-- `()→()` functions with the given bodies, memories and exports. -/
def withMems (mems : List Wasm.MemoryType) (exports : List Wasm.Export)
    (bodies : List Wasm.Expr := [[]]) (imports : List Wasm.Import := []) : Wasm.Module :=
  { types := [fnTy], imports, memories := mems, exports
    funcs := bodies.map fun b => ⟨⟨⟨0, by decide⟩⟩, [], b⟩ }

def mem (n : String) (i : Fin (2 ^ 32)) : Wasm.Export := ⟨n, .memory ⟨i⟩⟩
def run : Wasm.Export := ⟨"run", .func ⟨⟨0, by decide⟩⟩⟩

def memRun : Wasm.Module := withMems [⟨.i32, ⟨1, some 2⟩⟩] [mem "mem" 0, run]

def twoMems : Wasm.Module :=
  withMems [⟨.i32, ⟨0, none⟩⟩, ⟨.i64, ⟨2, some 3⟩⟩] [mem "b" 0, mem "a" 1, run]

/-- Production decompile, then render. -/
def text (m : Wasm.Module) : Except Convert.DecompileError String := do
  let d ← Convert.decompile m
  match Wax.Full.Render.render d with
  | .ok s => pure s
  | .error _ => Convert.unsupported "render"

/-! ## Exact text (evaluated) -/

#guard (text memRun).toOption == some
    "type t_0 = fn();\n#[export = \"mem\"]\nmemory m_0: i32 [1, 2];\n\
      #[export = \"run\"]\nfn f_0: t_0() {}\n"

#guard (text twoMems).toOption == some
    "type t_0 = fn();\n#[export = \"b\"]\nmemory m_0: i32 [0];\n\
      #[export = \"a\"]\nmemory m_1: i64 [2, 3];\n#[export = \"run\"]\nfn f_0: t_0() {}\n"

/-! ## Round trip (evaluated) -/

/-- The production round trip returns a module equal to `m` in every field. -/
meta def fixed (m : Wasm.Module) : Bool :=
  match RoundTrip.pipeline m with
  | .ok w => Bridge.moduleEq w m
  | .error _ => false

meta def rejected (m : Wasm.Module) (msg : String) : Bool :=
  match Convert.decompile m with
  | .error (.outOfDomain w) => w == msg
  | _ => false

meta def invalid (m : Wasm.Module) : Bool :=
  match Convert.decompile m with
  | .error (.input .invalid) => true
  | _ => false

#guard fixed memRun
#guard fixed twoMems
#guard fixed (withMems [⟨.i32, ⟨3, none⟩⟩] [mem "m" 0])
#guard fixed (withMems [⟨.i32, ⟨65536, some 65536⟩⟩] [run])
#guard fixed (withMems [⟨.i64, ⟨0, some (2 ^ 48)⟩⟩] [run])
-- An unexported memory next to an exported one.
#guard fixed (withMems [⟨.i32, ⟨1, none⟩⟩, ⟨.i32, ⟨1, none⟩⟩] [mem "second" 1, run])

/-! ## Size guards: invalid input -/

#guard invalid (withMems [⟨.i32, ⟨65537, none⟩⟩] [])
#guard invalid (withMems [⟨.i32, ⟨0, some 65537⟩⟩] [])
#guard invalid (withMems [⟨.i64, ⟨2 ^ 48 + 1, none⟩⟩] [])
#guard invalid (withMems [⟨.i32, ⟨3, some 2⟩⟩] [])

/-! ## Export order -/

def runFirst : Wasm.Module := withMems [⟨.i32, ⟨1, some 2⟩⟩] [run, mem "mem" 0]

theorem runFirst_rejected : text runFirst =
    .error (.outOfDomain "export order not reproducible by field order") := by
  kernel_rfl

theorem runFirst_normalized :
    ExportOrder.withFieldOrderExports runFirst = memRun := by
  kernel_rfl

/-! ## Imported fields, then memories, then defined fields -/

def imp : Wasm.Import := ⟨"env", "f", .func ⟨⟨0, by decide⟩⟩⟩

/-- An imported function (index 0), one memory and a defined function (index 1, body
`call 0`), with the given exports. -/
def importMix (exports : List Wasm.Export) : Wasm.Module :=
  withMems [⟨.i32, ⟨1, some 4⟩⟩] exports [[.call ⟨⟨0, by decide⟩⟩]] [imp]

def impE : Wasm.Export := ⟨"imp", .func ⟨⟨0, by decide⟩⟩⟩
def runE : Wasm.Export := ⟨"run", .func ⟨⟨1, by decide⟩⟩⟩

#guard fixed (importMix [impE, mem "m1" 0, mem "m2" 0, runE])
#guard fixed (importMix [impE, mem "m2" 0, mem "m1" 0, runE])
#guard rejected (importMix [mem "m1" 0, impE, runE]) "export order not reproducible by field order"

/-! ## Memory size and growth (evaluated) -/

def m0 : Wasm.MemIdx := ⟨0⟩
def m1 : Wasm.MemIdx := ⟨1⟩

def calls : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i64)]⟩⟩]⟩]
    memories := twoMems.memories
    funcs := [⟨⟨0⟩, [], [
      .memorySize m0, .drop, .intConst .i32 3, .memoryGrow m0, .drop,
      .memorySize m1, .memoryGrow m1, .drop, .intConst .i64 4294967297, .nop, .memoryGrow m1]⟩] }

#guard (text calls).toOption == some (
  "type t_0 = fn() -> i64;\nmemory m_0: i32 [0];\nmemory m_1: i64 [2, 3];\n" ++
  "fn f_0: t_0() -> i64 {\n" ++
  "    _ = m_0.size();\n    _ = m_0.grow(3);\n    _ = m_1.grow(m_1.size());\n" ++
  "    (4294967297 : i64);\n    nop;\n    m_1.grow(_);\n}\n")

/-- Decode the full binary compiler's output and compare the whole Core module.
Re-encode with the input's plain layout since the compiler can add custom sections. -/
meta def byteCycle (m : Wasm.Module) : Bool := (do
  let bytes ← (Bridge.encodeCore m).toOption
  let ast ← (Convert.decompileBytes bytes).toOption
  let src ← (Wax.Full.Render.render ast).toOption
  let compiled ← (Wax.Full.Pipeline.compile {} src.toUTF8).toOption
  let w ← Wasm.Binary.Core.decode? compiled
  let out ← (Bridge.encodeCore w).toOption
  return Bridge.moduleEq w m && out == bytes : Option Bool).getD false

#guard fixed calls
#guard byteCycle calls

-- Distinguish the two indices even when their address widths agree.
def crossMemory : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [i32]⟩⟩]⟩]
    memories := [⟨.i32, ⟨1, none⟩⟩, ⟨.i32, ⟨1, none⟩⟩]
    funcs := [⟨⟨0⟩, [], [.memorySize m0, .memoryGrow m1]⟩] }

#guard fixed crossMemory
#guard byteCycle crossMemory

-- Bad indices, stack underflow and a delta of the wrong width fail validation.
#guard invalid (withMems memRun.memories [] [[.memorySize m1, .drop]])
#guard invalid (withMems memRun.memories [] [[.intConst .i32 1, .memoryGrow m1, .drop]])
#guard invalid (withMems memRun.memories [] [[.memoryGrow m0, .drop]])

def wrongWidth : Wasm.Module :=
  withMems twoMems.memories [] [[.memorySize m0, .memoryGrow m1, .drop]]

#guard invalid wrongWidth
#guard (Bridge.encodeCore wrongWidth).toOption.any fun b =>
  match Convert.decompileBytes b with
  | .error (.input .invalid) => true
  | _ => false

-- One memory and a body computing and dropping its size. Change only the last byte
-- of the five-byte LEB128 index from padded zero to 2^32, which must never wrap to zero.
def sizeIndexBytes (last : UInt8) : ByteArray :=
  ⟨#[0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
     1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 5, 3, 1, 0, 0,
     10, 11, 1, 9, 0, 0x3f, 0x80, 0x80, 0x80, 0x80, last, 0x1a, 0x0b]⟩

#guard (Convert.decompileBytes (sizeIndexBytes 0)).toOption.isSome
#guard match Convert.decompileBytes (sizeIndexBytes 0x10) with
  | .error (.input (.undecodable _)) => true
  | _ => false

/-! ## Unsupported controls -/

-- A memory import, unexported: rejected as an import. Exported, it has no field to carry the
-- export, so the export-order check rejects it first.
#guard rejected (withMems [] [] (imports := [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]))
  "imports other than functions and globals"
#guard rejected (withMems [] [mem "m" 0] (imports := [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]))
  "export order not reproducible by field order"
#guard rejected { memRun with data := [⟨"hi".toUTF8, .passive⟩] }
  "tables, data, element segments or tags"
#guard rejected (withMems memRun.memories [] [[.memorySize m0, .memoryGrow m1, .drop]]
    [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]) "imports other than functions and globals"
#guard rejected (withMems memRun.memories []
    [[.intConst .i32 0, .intConst .i32 0, .intConst .i32 1, .memoryFill m0]])
  "instruction outside slice 1"

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.MemoryTests
