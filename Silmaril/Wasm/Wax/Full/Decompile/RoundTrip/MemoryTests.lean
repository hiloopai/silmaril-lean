module

import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs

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
* **Unsupported controls.** Memory imports, data segments and memory instructions are still
  rejected (`outOfDomain`). Memory-free modules keep their earlier output (`Convert.Tests`).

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

/-! ## Unsupported controls -/

-- A memory import, unexported: rejected as an import. Exported, it has no field to carry the
-- export, so the export-order check rejects it first.
#guard rejected (withMems [] [] (imports := [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]))
  "imports other than functions and globals"
#guard rejected (withMems [] [mem "m" 0] (imports := [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩]))
  "export order not reproducible by field order"
#guard rejected { memRun with data := [⟨"hi".toUTF8, .passive⟩] }
  "tables, data, element segments or tags"
#guard (match Convert.decompile (withMems [⟨.i32, ⟨1, none⟩⟩] [run]
    [[.memorySize ⟨⟨0, by decide⟩⟩, .drop]]) with
  | .error (.outOfDomain _) => true
  | _ => false)

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.MemoryTests
