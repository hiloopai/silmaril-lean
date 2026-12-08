module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs

/-! # Explicit export-order normalization: stability on a concrete module

`threeExports` is `gConstI32 7` (one global, one function) with exports
`["run" ↦ func 0, "b" ↦ global 0, "a" ↦ global 0]`. Normalization moves the two global exports
before the function export and keeps `"b"` before `"a"`: it reorders only exports of different
targets, and does not sort names. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportNormalizeTests

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize
open Silmaril.Wasm.Wax.Full.Decompile.Param

def runE : Export := ⟨"run", .func ⟨⟨0, by decide⟩⟩⟩
def bE : Export := ⟨"b", .global ⟨⟨0, by decide⟩⟩⟩
def aE : Export := ⟨"a", .global ⟨⟨0, by decide⟩⟩⟩

def threeExports : Wasm.Module := { gConstI32 7 with exports := [runE, bE, aE] }

theorem normalized_threeExports :
    (withFieldOrderExports threeExports).exports = [bE, aE, runE] := rfl

theorem bounds_threeExports :
    nfi threeExports + threeExports.funcs.length ≤ 2 ^ 32 ∧
      ngi threeExports + threeExports.globals.length ≤ 2 ^ 32 ∧
        threeExports.memories.length ≤ 2 ^ 32 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem targets_threeExports :
    ∀ e ∈ threeExports.exports, e.index ∈ fieldTargets threeExports := by
  show ∀ e ∈ [runE, bE, aE], e.index ∈ [bE.index, runE.index]
  decide

theorem not_inFieldOrder_threeExports : ¬ExportsInFieldOrder threeExports := by
  rw [exportsInFieldOrder_iff]
  show ¬[bE, aE, runE] = [runE, bE, aE]
  decide

/-- The global's exports keep their order, `"b"` before `"a"`. -/
theorem global_exports_kept :
    (withFieldOrderExports threeExports).exports.filter (fun e => e.index == bE.index) =
      [bE, aE] := by
  rw [withFieldOrderExports_filter _ bounds_threeExports.1 bounds_threeExports.2.1
    bounds_threeExports.2.2 targets_threeExports]
  decide

theorem perm_threeExports :
    (withFieldOrderExports threeExports).exports.Perm threeExports.exports :=
  withFieldOrderExports_perm_of_bounds _ bounds_threeExports.1 bounds_threeExports.2.1
    bounds_threeExports.2.2 targets_threeExports

theorem normalized_ne_threeExports : withFieldOrderExports threeExports ≠ threeExports :=
  normalized_ne_of_not_inFieldOrder not_inFieldOrder_threeExports

theorem idem_threeExports :
    withFieldOrderExports (withFieldOrderExports threeExports) =
      withFieldOrderExports threeExports :=
  withFieldOrderExports_idem _ bounds_threeExports.1 bounds_threeExports.2.1
    bounds_threeExports.2.2

end Silmaril.Wasm.Wax.Full.Decompile.ExportNormalizeTests
