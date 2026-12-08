module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportBounds.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

/-! # What decoding guarantees about exports: two decoded modules

Both byte strings are hand-written binary modules with one type `() → ()` and one function.
* `oorBytes` exports `"f" ↦ func 5`: there is no function 5. The production decoder accepts it
  (it does not range-check export indices); the capacity bounds hold anyway, as for every
  decoded module; it is invalid; and its export does not target a field.
* `memBytes` adds a memory and exports `"m" ↦ memory 0`. It decodes and is valid, but the export
  is not a function or global export, so the target premise fails and normalization would drop
  it: the kind condition `FieldKindExports` cannot be omitted, even for valid modules. -/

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

def ty : Wasm.RecType := ⟨[⟨true, [], .func ⟨[], []⟩⟩]⟩
def fn : Wasm.Func := ⟨⟨⟨0, by decide⟩⟩, [], []⟩

def oorModule : Wasm.Module :=
  { types := [ty], funcs := [fn], exports := [⟨"f", .func ⟨⟨5, by decide⟩⟩⟩] }

def memModule : Wasm.Module :=
  { types := [ty], funcs := [fn], memories := [⟨.i32, ⟨1, none⟩⟩],
    exports := [⟨"m", .memory ⟨⟨0, by decide⟩⟩⟩] }

/-! ## An export of a function that does not exist -/

theorem decode_oor : Binary.Core.Decode.decodeModule oorBytes = .ok oorModule := by
  kernel_rfl

/-- Capacity holds for every decoded module, this one included. -/
theorem oor_bounds :
    nfi oorModule + oorModule.funcs.length ≤ 2 ^ 32 ∧
      ngi oorModule + oorModule.globals.length ≤ 2 ^ 32 :=
  decode_bounds decode_oor

theorem oor_fieldKind : FieldKindExports oorModule := by decide

/-- The export does not target a field: the target premise fails. -/
theorem oor_not_target :
    (⟨"f", .func ⟨⟨5, by decide⟩⟩⟩ : Export).index ∉ fieldTargets oorModule := by
  decide

theorem oor_invalid : ¬Validation.ModuleValid oorModule := by
  rw [← Validation.validate?_isSome_iff]
  decide +kernel

/-! ## A valid memory export -/

theorem decode_mem : Binary.Core.Decode.decodeModule memBytes = .ok memModule := by
  kernel_rfl

theorem mem_valid : Validation.ModuleValid memModule := by
  rw [← Validation.validate?_isSome_iff]
  decide +kernel

theorem mem_not_fieldKind : ¬FieldKindExports memModule := by decide

/-- The target premise fails for this valid decoded module. -/
theorem mem_not_targets : ¬∀ e ∈ memModule.exports, e.index ∈ fieldTargets memModule := by
  rw [exportTargets_iff_of_valid mem_valid]
  exact mem_not_fieldKind

/-- Normalization would drop the memory export. -/
theorem mem_normalized_exports : (withFieldOrderExports memModule).exports = [] := rfl

end Silmaril.Wasm.Wax.Full.Decompile.ExportBoundsTests
