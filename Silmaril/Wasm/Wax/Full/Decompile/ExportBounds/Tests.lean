module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportBounds.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

/-! # What decoding guarantees about exports: four decoded modules

Both byte strings are hand-written binary modules with one type `() → ()` and one function.
* `oorBytes` exports `"f" ↦ func 5`: there is no function 5. The production decoder accepts it
  (it does not range-check export indices); the capacity bounds hold anyway, as for every
  decoded module; it is invalid; and its export does not target a field.
* `memBytes` adds a defined memory and exports `"m" ↦ memory 0`. It decodes, is valid, has no
  memory import, and its export targets the memory's field, which normalization keeps.
* `tabBytes` adds a table instead and exports `"t" ↦ table 0`. It decodes and is valid, but the
  export is not a function, global or memory export, so the target premise fails and
  normalization would drop it: the kind condition `FieldKindExports` cannot be omitted, even for
  valid modules.
* `impBytes` imports a memory and exports `"m" ↦ memory 0`, the imported memory. It decodes and
  is valid, and the export is of a field kind, but there is no defined memory, so there is no
  memory target and the target premise fails: the premise `nmi m = 0` cannot be omitted either.
  (With a defined memory as well, the export of imported memory `0` would coincide with the
  zero-based target of the first defined memory; that is why the target results are stated only
  under `nmi m = 0`.) -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportBoundsTests

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder Silmaril.Wasm.Wax.Full.Decompile.ExportBounds

def header : List UInt8 := [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
def typeSec : List UInt8 := [0x01, 0x04, 0x01, 0x60, 0x00, 0x00]
def funcSec : List UInt8 := [0x03, 0x02, 0x01, 0x00]
def codeSec : List UInt8 := [0x0a, 0x04, 0x01, 0x02, 0x00, 0x0b]

/-- One function, exported as `"f" ↦ func 5`. -/
def oorBytes : ByteArray :=
  ⟨(header ++ typeSec ++ funcSec ++ [0x07, 0x05, 0x01, 0x01, 0x66, 0x00, 0x05] ++
    codeSec).toArray⟩

/-- One function and one memory, exported as `"m" ↦ memory 0`. -/
def memBytes : ByteArray :=
  ⟨(header ++ typeSec ++ funcSec ++ [0x05, 0x03, 0x01, 0x00, 0x01] ++
    [0x07, 0x05, 0x01, 0x01, 0x6d, 0x02, 0x00] ++ codeSec).toArray⟩

/-- One function and one table, exported as `"t" ↦ table 0`. -/
def tabBytes : ByteArray :=
  ⟨(header ++ typeSec ++ funcSec ++ [0x04, 0x04, 0x01, 0x70, 0x00, 0x01] ++
    [0x07, 0x05, 0x01, 0x01, 0x74, 0x01, 0x00] ++ codeSec).toArray⟩

/-- One function and one imported memory `"e" "m"`, exported as `"m" ↦ memory 0`. -/
def impBytes : ByteArray :=
  ⟨(header ++ typeSec ++ [0x02, 0x08, 0x01, 0x01, 0x65, 0x01, 0x6d, 0x02, 0x00, 0x01] ++
    funcSec ++ [0x07, 0x05, 0x01, 0x01, 0x6d, 0x02, 0x00] ++ codeSec).toArray⟩

def ty : Wasm.RecType := ⟨[⟨true, [], .func ⟨[], []⟩⟩]⟩
def fn : Wasm.Func := ⟨⟨⟨0, by decide⟩⟩, [], []⟩

def oorModule : Wasm.Module :=
  { types := [ty], funcs := [fn], exports := [⟨"f", .func ⟨⟨5, by decide⟩⟩⟩] }

def memModule : Wasm.Module :=
  { types := [ty], funcs := [fn], memories := [⟨.i32, ⟨1, none⟩⟩],
    exports := [⟨"m", .memory ⟨⟨0, by decide⟩⟩⟩] }

def funcref : Wasm.RefType := ⟨true, .abstract .func⟩

def tabModule : Wasm.Module :=
  { types := [ty], funcs := [fn], tables := [⟨⟨.i32, ⟨1, none⟩, funcref⟩, [.refNull funcref.heap]⟩],
    exports := [⟨"t", .table ⟨⟨0, by decide⟩⟩⟩] }

def impModule : Wasm.Module :=
  { types := [ty], funcs := [fn], imports := [⟨"e", "m", .memory ⟨.i32, ⟨1, none⟩⟩⟩],
    exports := [⟨"m", .memory ⟨⟨0, by decide⟩⟩⟩] }

/-! ## An export of a function that does not exist -/

theorem decode_oor : Binary.Core.Decode.decodeModule oorBytes = .ok oorModule := by
  kernel_rfl

/-- Capacity holds for every decoded module, this one included. -/
theorem oor_bounds :
    nfi oorModule + oorModule.funcs.length ≤ 2 ^ 32 ∧
      ngi oorModule + oorModule.globals.length ≤ 2 ^ 32 ∧ oorModule.memories.length ≤ 2 ^ 32 :=
  decode_bounds decode_oor

theorem oor_fieldKind : FieldKindExports oorModule := by decide

/-- The export does not target a field: the target premise fails. -/
theorem oor_not_target :
    (⟨"f", .func ⟨⟨5, by decide⟩⟩⟩ : Export).index ∉ fieldTargets oorModule := by
  decide

theorem oor_invalid : ¬Validation.ModuleValid oorModule := by
  rw [← Validation.validate?_isSome_iff]
  decide +kernel

/-! ## A valid export of a defined memory -/

theorem decode_mem : Binary.Core.Decode.decodeModule memBytes = .ok memModule := by
  kernel_rfl

theorem mem_valid : Validation.ModuleValid memModule := by
  rw [← Validation.validate?_isSome_iff]
  decide +kernel

theorem mem_fieldKind : FieldKindExports memModule := by decide

theorem mem_nmi : nmi memModule = 0 := rfl

/-- The target premise holds, through validation. -/
theorem mem_targets : ∀ e ∈ memModule.exports, e.index ∈ fieldTargets memModule :=
  exportTargets_of_valid mem_valid mem_fieldKind mem_nmi

/-- Normalization keeps the memory export. -/
theorem mem_normalized_exports :
    (withFieldOrderExports memModule).exports = memModule.exports := rfl

/-- All of `normalize_of_decode` applies. -/
example := normalize_of_decode decode_mem mem_valid mem_fieldKind mem_nmi

/-! ## A valid table export -/

theorem decode_tab : Binary.Core.Decode.decodeModule tabBytes = .ok tabModule := by
  kernel_rfl

theorem tab_valid : Validation.ModuleValid tabModule := by
  rw [← Validation.validate?_isSome_iff]
  decide +kernel

theorem tab_not_fieldKind : ¬FieldKindExports tabModule := by decide

/-- The target premise fails for this valid decoded module. -/
theorem tab_not_targets : ¬∀ e ∈ tabModule.exports, e.index ∈ fieldTargets tabModule := by
  rw [exportTargets_iff_of_valid tab_valid rfl]
  exact tab_not_fieldKind

/-- Normalization would drop the table export. -/
theorem tab_normalized_exports : (withFieldOrderExports tabModule).exports = [] := rfl

/-! ## A valid export of an imported memory -/

theorem decode_imp : Binary.Core.Decode.decodeModule impBytes = .ok impModule := by
  kernel_rfl

theorem imp_valid : Validation.ModuleValid impModule := by
  rw [← Validation.validate?_isSome_iff]
  decide +kernel

theorem imp_fieldKind : FieldKindExports impModule := by decide

theorem imp_nmi : nmi impModule = 1 := rfl

/-- The target premise fails, although the module is valid and the export is of a field kind:
`nmi m = 0` is needed. -/
theorem imp_not_targets : ¬∀ e ∈ impModule.exports, e.index ∈ fieldTargets impModule := by
  decide

end Silmaril.Wasm.Wax.Full.Decompile.ExportBoundsTests
