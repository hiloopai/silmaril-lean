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
* **Instructions.** Size, growth, fill, copy, full-width scalar and packed integer accesses use source and
  the Wax writer's plain-layout bytes, including mixed widths and stack holes.
* **Imports.** A sole unexported memory retains its position and external names.
* **Unsupported controls.** Other memory import layouts, data segments and vector accesses are rejected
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

/-! ## Fill and copy (evaluated) -/

def m2 : Wasm.MemIdx := ⟨2⟩

def bulkModule (body : Wasm.Expr) : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[i32, .num (.int .i64)], []⟩⟩]⟩]
    memories := [⟨.i32, ⟨1, none⟩⟩, ⟨.i64, ⟨1, none⟩⟩, ⟨.i64, ⟨2, none⟩⟩]
    funcs := [⟨⟨0⟩, [], body⟩] }

def p32 : Wasm.Instr := .localGet ⟨0⟩
def p64 : Wasm.Instr := .localGet ⟨1⟩

def bulk : Wasm.Module := bulkModule [
  p32, .intConst .i32 300, .intConst .i32 7, .memoryFill m0,
  p64, .intConst .i32 301, .intConst .i64 4294967297, .memoryFill m1,
  p32, .intConst .i32 2, .intConst .i32 3, .memoryCopy m0 m0,
  p64, .intConst .i64 2, .intConst .i64 3, .memoryCopy m1 m2,
  p64, p32, .intConst .i32 4, .memoryCopy m1 m0,
  p32, p64, .intConst .i32 5, .memoryCopy m0 m1,
  p64, .nop, p32, .intConst .i64 6, .memoryFill m2,
  .unreachable, .memoryFill m1, .memoryCopy m2 m2,
  .intConst .i32 9, .memoryCopy m0 m0, .intConst .i32 303, .intConst .i64 10, .memoryFill m2]

#guard (text bulk).toOption == some (
  "type t_0 = fn(i32, i64);\nmemory m_0: i32 [1];\nmemory m_1: i64 [1];\n" ++
  "memory m_2: i64 [2];\nfn f_0: t_0(x_0: i32, x_1: i64) {\n" ++
  "    m_0.fill(x_0, 300, 7);\n    m_1.fill(x_1, 301, (4294967297 : i64));\n" ++
  "    m_0.copy(x_0, 2, 3);\n    m_1.copy(m_2, x_1, (2 : i64), (3 : i64));\n" ++
  "    m_1.copy(m_0, x_1, x_0, 4);\n    m_0.copy(m_1, x_0, x_1, 5);\n" ++
  "    x_1;\n    nop;\n    m_2.fill(_, x_0, (6 : i64));\n" ++
  "    unreachable;\n    m_1.fill(_, _, _);\n    m_2.copy(_, _, _);\n" ++
  "    m_0.copy(_, _, 9);\n    m_2.fill(_, 303, (10 : i64));\n}\n")

#guard fixed bulk
#guard byteCycle bulk

-- The fill value is i32. Copy takes each memory's address width and the narrower length.
#guard invalid (bulkModule [p64, p64, p64, .memoryFill m1])
#guard invalid (bulkModule [p64, p32, p32, .memoryFill m1])
#guard invalid (bulkModule [p64, p32, p64, .memoryCopy m1 m0])
#guard invalid (bulkModule [p32, p64, p32, .memoryCopy m1 m0])
#guard invalid (bulkModule [.memoryFill m1])
#guard invalid (bulkModule [.memoryCopy m1 m0])
#guard invalid (bulkModule [.unreachable, .memoryFill ⟨3⟩])
#guard invalid (bulkModule [.unreachable, .memoryCopy m1 ⟨3⟩])
#guard invalid (bulkModule [.unreachable, .memoryCopy ⟨3⟩ m1])

-- The source name is static. Even with no concrete operands after unreachable,
-- both entry points must preserve both memory indices.
def copyHoles : Wasm.Module := bulkModule [.unreachable, .memoryCopy m2 m0]

#guard fixed copyHoles
#guard byteCycle copyHoles

-- One, two and three leading holes, a hole nested in the destination, and a
-- same-memory copy. The nops separate operands from their consumers.
def copyStack : Wasm.Module :=
  let m3 : Wasm.MemIdx := ⟨3⟩
  let m := bulkModule [
    p32, .nop, .intConst .i32 2, .intConst .i32 3, .memoryCopy m3 m0,
    p64, .intConst .i64 2, .nop, .intConst .i64 4294967297, .memoryCopy m1 m2,
    p32, p64, .intConst .i32 5, .nop, .memoryCopy m0 m1,
    p64, .nop, .intConst .i64 1, .intBinOp .i64 .add, p32, .intConst .i32 4, .memoryCopy m1 m0,
    p32, .nop, .intConst .i32 9, .intConst .i32 10, .memoryCopy m3 m3,
    .unreachable, .memoryCopy m2 m0, .intConst .i64 1, .memoryCopy m2 m1]
  { m with memories := m.memories ++ [⟨.i32, ⟨2, none⟩⟩] }

#guard fixed copyStack
#guard byteCycle copyStack

/-! ## Full-width scalar accesses (evaluated) -/

-- Both address widths for each value type. Include every legal alignment exponent,
-- unsigned offsets at the address-width limits, and two distinct i64 memories.
def scalar : Wasm.Module := bulkModule [
  p64, p32, .intLoad .i32 none m0 ⟨0, 4294967295⟩, .intStore .i32 none m1 ⟨2, 4294967296⟩,
  p32, p64, .intLoad .i32 none m2 ⟨1, 17⟩, .intStore .i32 none m0 ⟨2, 0⟩,
  p32, p64, .intLoad .i64 none m1 ⟨3, 18446744073709551615⟩, .intStore .i64 none m0 ⟨1, 9⟩,
  p64, p32, .intLoad .i64 none m0 ⟨2, 6⟩, .intStore .i64 none m2 ⟨0, 18446744073709551615⟩,
  p32, p64, .floatLoad .f32 m2 ⟨0, 13⟩, .floatStore .f32 m0 ⟨2, 0⟩,
  p64, p32, .floatLoad .f32 m0 ⟨1, 0⟩, .floatStore .f32 m1 ⟨2, 9⟩,
  p64, p32, .floatLoad .f64 m0 ⟨3, 0⟩, .floatStore .f64 m2 ⟨0, 11⟩,
  p32, p64, .floatLoad .f64 m1 ⟨2, 9⟩, .floatStore .f64 m0 ⟨1, 4294967295⟩]

#guard fixed scalar
#guard byteCycle scalar

def scalarStack : Wasm.Module := bulkModule [
  p64, .nop, .intConst .i64 1, .intBinOp .i64 .add, .floatLoad .f32 m1 ⟨2, 3⟩, .drop,
  p32, p64, .nop, .intStore .i64 none m0 ⟨1, 7⟩,
  p64, .nop, p32, .floatLoad .f64 m0 ⟨3, 0⟩, .floatStore .f64 m2 ⟨2, 1⟩,
  .unreachable, .intLoad .i32 none m1 ⟨2, 0⟩, .drop, .intStore .i32 none m0 ⟨0, 3⟩,
  .intStore .i64 none m2 ⟨3, 0⟩, .floatStore .f32 m0 ⟨1, 1⟩, .floatStore .f64 m1 ⟨3, 2⟩]

#guard fixed scalarStack
#guard byteCycle scalarStack

-- Inline casts fuse into i64.load32_s/u. Keep each ordinary load and extension separate.
def loadExtend : Wasm.Module := bulkModule [
  p64, .intLoad .i32 none m2 ⟨1, 4294967296⟩, .convert (.extend .signed), .drop,
  p32, .intLoad .i32 none m0 ⟨0, 0⟩, .convert (.extend .unsigned), .drop]

#guard (text loadExtend).toOption == some (
  "type t_0 = fn(i32, i64);\nmemory m_0: i32 [1];\nmemory m_1: i64 [1];\n" ++
  "memory m_2: i64 [2];\nfn f_0: t_0(x_0: i32, x_1: i64) {\n" ++
  "    m_2.load32(x_1, offset: 4294967296, align: 2);\n    _ = _ as i64_s;\n" ++
  "    m_0.load32(x_0, offset: 0, align: 1);\n    _ = _ as i64_u;\n}\n")
#guard fixed loadExtend
#guard byteCycle loadExtend

meta def invalidBoth (m : Wasm.Module) : Bool :=
  invalid m && (Bridge.encodeCore m).toOption.any fun b =>
    match Convert.decompileBytes b with
    | .error (.input .invalid) => true
    | _ => false

-- Alignment is bounded by the value width, offset and address by the memory width.
#guard invalidBoth (bulkModule [p64, .intLoad .i32 none m1 ⟨3, 0⟩, .drop])
#guard invalidBoth (bulkModule [p32, p64, .intStore .i64 none m0 ⟨3, 4294967296⟩])
#guard invalidBoth (bulkModule [p32, .floatLoad .f64 m2 ⟨3, 0⟩, .drop])
#guard invalidBoth (bulkModule [p64, p64, .intStore .i32 none m1 ⟨2, 0⟩])
#guard invalidBoth (bulkModule [.unreachable, .floatStore .f32 ⟨3⟩ ⟨0, 0⟩])
#guard invalidBoth (bulkModule [.intLoad .i64 none m0 ⟨3, 0⟩, .drop])

-- The tenth offset byte of an i32.load on a 64-bit memory distinguishes 2^63
-- from the malformed 2^64. The latter must never wrap to zero.
def offsetBytes (last : UInt8) : ByteArray :=
  ⟨#[0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
     1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 5, 3, 1, 4, 0,
     10, 19, 1, 17, 0, 0x42, 0, 0x28, 2,
     0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, last, 0x1a, 0x0b]⟩

#guard (Convert.decompileBytes (offsetBytes 1)).toOption.isSome
#guard match Convert.decompileBytes (offsetBytes 2) with
  | .error (.input (.undecodable _)) => true
  | _ => false

/-! ## Packed integer loads and stores (evaluated) -/

-- Both signs for each legal width pair, with different memory and address widths
-- on the two sides. The packed width bounds alignment, the address width bounds offset.
def packed : Wasm.Module := bulkModule <|
  ([(.i32, .i8, 0), (.i32, .i16, 1), (.i64, .i8, 0), (.i64, .i16, 1), (.i64, .i32, 2)] :
    List (Wasm.IntType × Wasm.PackSize × Fin (2 ^ 32))).flatMap fun (t, w, e) =>
    [p64, p32, .intLoad t (some (w, .signed)) m0 ⟨0, 4294967295⟩,
      .intStore t (some w) m1 ⟨e, 18446744073709551615⟩,
     p32, p64, .intLoad t (some (w, .unsigned)) m2 ⟨e, 18446744073709551615⟩,
      .intStore t (some w) m0 ⟨0, 4294967295⟩]

#guard fixed packed
#guard byteCycle packed

def packedStack : Wasm.Module := bulkModule [
  p64, .nop, .intConst .i64 1, .intBinOp .i64 .add, .intLoad .i32 (some (.i8, .signed)) m1 ⟨0, 3⟩,
  .convert (.extend .unsigned), .convert .wrap, .drop,
  p32, .intLoad .i32 (some (.i16, .unsigned)) m0 ⟨1, 0⟩, .convert (.extend .signed), .drop,
  p64, .intLoad .i64 (some (.i32, .signed)) m2 ⟨1, 4294967296⟩, .convert .wrap, .drop,
  p32, p64, .nop, .intStore .i64 (some .i32) m0 ⟨1, 9⟩,
  p64, .nop, p32, .intStore .i32 (some .i8) m1 ⟨0, 0⟩,
  .unreachable, .intLoad .i64 (some (.i32, .unsigned)) m2 ⟨2, 0⟩, .drop,
  .intStore .i64 (some .i16) m1 ⟨1, 7⟩, .intStore .i64 (some .i32) m1 ⟨2, 0⟩,
  .intStore .i32 (some .i16) m1 ⟨0, 3⟩]

#guard fixed packedStack
#guard byteCycle packedStack

-- With no concrete value, a bare hole silently selects i32.store8. The emitted
-- ascription must distinguish two valid inputs without inserting a conversion.
def deadStore8 (t : Wasm.IntType) : Wasm.Module :=
  withMems [⟨.i32, ⟨1, none⟩⟩] [] [[.unreachable, .intStore t (some .i8) m0 ⟨0, 0⟩]]

#guard (Wax.Full.Pipeline.compile {}
    "memory m: i32 [1]; fn f() { unreachable; m.store8(_, _); }".toUTF8).toOption.any fun b =>
  (Wasm.Binary.Core.decode? b).any fun m =>
    Bridge.moduleEq m (deadStore8 .i32) && !Bridge.moduleEq m (deadStore8 .i64)

#guard (text (deadStore8 .i64)).toOption == some (
  "type t_0 = fn();\nmemory m_0: i32 [1];\nfn f_0: t_0() {\n" ++
  "    unreachable;\n    m_0.store8(_, (_ : i64), offset: 0, align: 1);\n}\n")
#guard fixed (deadStore8 .i64) && byteCycle (deadStore8 .i64)
#guard fixed (deadStore8 .i32) && byteCycle (deadStore8 .i32)

-- Direct conversion also rejects an equal-width pack and an over-aligned byte store.
#guard !(Convert.node [] 0 (.intLoad .i32 (some (.i32, .unsigned)) m0 ⟨2, 0⟩)
    [Convert.hole] []).isOk
#guard !(Convert.node [] 0 (.intStore .i64 (some .i8) m1 ⟨1, 0⟩)
    [Convert.hole, Convert.hole] []).isOk

-- Invalid packed widths have no opcode. Other failures are checked on both paths.
#guard invalid (bulkModule [p32, .intLoad .i32 (some (.i32, .signed)) m0 ⟨2, 0⟩, .drop])
#guard invalid (bulkModule [p64, p64, .intStore .i64 (some .i64) m1 ⟨3, 0⟩])
#guard invalidBoth (bulkModule [p64, .intLoad .i64 (some (.i8, .unsigned)) m2 ⟨1, 0⟩, .drop])
#guard invalidBoth (bulkModule [p32, p64, .intStore .i64 (some .i16) m0 ⟨0, 4294967296⟩])
#guard invalidBoth (bulkModule [p32, .intLoad .i32 (some (.i8, .signed)) m1 ⟨0, 0⟩, .drop])
#guard invalidBoth (bulkModule [p64, p32, .intStore .i64 (some .i8) m1 ⟨0, 0⟩])
#guard invalidBoth (bulkModule [.unreachable, .intStore .i64 (some .i32) ⟨3⟩ ⟨0, 0⟩])

/-! ## Sole unexported memory import (evaluated) -/

def import32 : Wasm.Import := ⟨"env", "heap", .memory ⟨.i32, ⟨1, none⟩⟩⟩
def import64 : Wasm.Import := ⟨"host", "wide heap", .memory ⟨.i64, ⟨1, some 3⟩⟩⟩

-- Exercise both import orders, the imported and defined function indices, and
-- a load/store pair with i64 addresses and i32 values at memory index zero.
#guard fixed (withMems [] [impE, runE] [[.memorySize m0, .drop]]
  [⟨"env", "base", .global ⟨.const, .num (.int .i32)⟩⟩, import32, imp])
#guard fixed (withMems [] [impE, runE]
  [[.intConst .i64 8, .intConst .i64 0, .intLoad .i32 none m0 ⟨1, 4⟩,
    .intStore .i32 none m0 ⟨2, 0⟩]] [imp, import64])
#guard invalid (withMems [] [] [[.memorySize m1, .drop]] [import32])
#guard invalid (withMems [] [] [[.intConst .i32 0, .intLoad .i32 none m0 ⟨2, 0⟩, .drop]] [import64])

/-! ## Unsupported controls -/

#guard rejected (withMems [] [] (imports := [import32, import64]))
  "an imported memory must be the only memory"
#guard rejected (withMems [] [mem "m" 0] (imports := [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]))
  "export order not reproducible by field order"
#guard rejected { memRun with data := [⟨"hi".toUTF8, .passive⟩] }
  "tables, data, element segments or tags"
#guard rejected (withMems memRun.memories [] [[.memorySize m0, .memoryGrow m1, .drop]]
    [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]) "an imported memory must be the only memory"

meta def outsideSlice (m : Wasm.Module) : Bool :=
  rejected m "instruction outside slice 1" && (Bridge.encodeCore m).toOption.any fun b =>
    match Convert.decompileBytes b with
    | .error (.outOfDomain "instruction outside slice 1") => true
    | _ => false

#guard outsideSlice (bulkModule [p32, .vecLoad .full m0 ⟨4, 0⟩, .drop])
#guard outsideSlice (bulkModule [.unreachable, .vecStore m1 ⟨4, 0⟩])

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.MemoryTests
