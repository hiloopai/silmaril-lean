module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportOrder

@[expose] public section

/-! # Export order: necessity, reordering and a sortedness characterization

What production `Convert.decompile` does with the export section, stated exactly.

* **Necessity.** `decompile m = .ok d` implies `ExportsInFieldOrder m`; a module failing the
  check is rejected whatever else it contains (`decompile_ne_ok_of_not_inFieldOrder`).
* **Exact form of the check.** `ExportsInFieldOrder m` iff `loweredExports` returns the export
  section itself (`exportsInFieldOrder_iff`), that is, iff the export section equals its
  grouping by target in field order (`exportsInFieldOrder_iff_blocks`).
* **Sortedness.** When `fieldTargets m` has no duplicates, `ExportsInFieldOrder m` iff every
  export targets a field-order target and the exports are sorted by the target's position
  (`targetRank`), nondecreasing (`exportsInFieldOrder_iff_sorted`). Exports of one target keep
  their relative order; there is no condition on names.
* **Up to reordering.** When `fieldTargets m` has no duplicates, `loweredExports` is a
  permutation of the export section iff every export targets an element of `fieldTargets m`
  (`loweredExports_perm_iff`). Exports of tables and tags, exports of function and global
  indices beyond the imported and defined ones, and memory exports with index at least
  `m.memories.length`, are not in `fieldTargets m`: they are dropped by `loweredExports`, so such
  modules are excluded by the hypothesis. The memory targets are numbered from `0` without the
  offset of memory imports, so when imports and definitions coexist a memory target need
  not be an actual defined memory.
* **Representative.** Under the same hypotheses `withFieldOrderExports m` passes the check and its
  export section is a permutation of `m`'s (`withFieldOrderExports_inFieldOrder`,
  `withFieldOrderExports_perm`). It is a different Core module exactly when `m` fails the check
  (`withFieldOrderExports_eq_self_iff`). No general byte-level statement is made: different
  encoder outputs are shown only for the concrete `b = 7` example in `ExportOrder.Tests`. No
  semantic or observational equivalence between the two is claimed. Passing the export check
  does not make `decompile` succeed: its other checks (input validation, imported start
  function, unsupported memory import layouts, tables, data, element segments, tags, unsupported instructions)
  still apply.

**When `fieldTargets m` has no duplicates.** Up to reordering, `fieldTargets m` is the function
targets `idx 0, …, idx (nfi m + m.funcs.length - 1)`, the global targets
`idx 0, …, idx (ngi m + m.globals.length - 1)` and the zero-based memory targets
`idx 0, …, idx (m.memories.length - 1)`, one per defined memory (`fieldTargets_perm`): `nfi` and `ngi` count exactly
the function and global imports that `importTargets` numbers. Since `Convert.idx` reduces
modulo `2^32`, `(fieldTargets m).Nodup` holds iff all three index spaces fit:
`nfi m + m.funcs.length ≤ 2^32`, `ngi m + m.globals.length ≤ 2^32` and
`m.memories.length ≤ 2^32` (`fieldTargets_nodup_iff`). The `_of_bounds` corollaries restate the sortedness, permutation and
representative theorems with these bounds in place of the `Nodup` hypothesis.

The bounds are not derived from validation or decompile success. `Validation.ModuleOk` (which
`Input.ofModule` decides) constrains each import, function and global separately and has no
premise on their number, and `decompile` adds no count check, so no statement of the form
`decompile m = .ok d → (fieldTargets m).Nodup` is made here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportOrder

open Silmaril.Wasm

/-- `loweredExports`, with production's arguments, groups the exports by target in field order. -/
theorem loweredExports_eq (m : Wasm.Module) :
    Convert.loweredExports m (nfi m) (ngi m) =
      (fieldTargets m).flatMap fun x => m.exports.filter fun e => e.index == x := rfl

theorem exportsInFieldOrder_iff (m : Wasm.Module) :
    ExportsInFieldOrder m ↔ Convert.loweredExports m (nfi m) (ngi m) = m.exports :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.exportsInFieldOrder_iff m

theorem exportsInFieldOrder_iff_blocks (m : Wasm.Module) :
    ExportsInFieldOrder m ↔
      ((fieldTargets m).flatMap fun x => m.exports.filter fun e => e.index == x) = m.exports :=
  exportsInFieldOrder_iff m

/-- **Necessity**: production `decompile` succeeds only on modules in field order. -/
theorem exportsInFieldOrder_of_decompile {m : Wasm.Module} {d : Module Loc}
    (h : Convert.decompile m = .ok d) : ExportsInFieldOrder m :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.fieldOrder_of_decompile h

theorem decompile_ne_ok_of_not_inFieldOrder {m : Wasm.Module} (h : ¬ExportsInFieldOrder m)
    (d : Module Loc) : Convert.decompile m ≠ .ok d :=
  fun hd => h (exportsInFieldOrder_of_decompile hd)

/-- **Sortedness characterization** of the check. -/
theorem exportsInFieldOrder_iff_sorted (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    ExportsInFieldOrder m ↔ (∀ e ∈ m.exports, e.index ∈ fieldTargets m) ∧
      m.exports.Pairwise fun a b => targetRank m a.index ≤ targetRank m b.index :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.exportsInFieldOrder_iff_sorted m hT

/-- **Up to reordering**, exactly when every export targets a field. -/
theorem loweredExports_perm_iff (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    (Convert.loweredExports m (nfi m) (ngi m)).Perm m.exports ↔
      ∀ e ∈ m.exports, e.index ∈ fieldTargets m :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.loweredExports_perm_iff m hT

theorem loweredExports_perm (m : Wasm.Module) (hT : (fieldTargets m).Nodup)
    (hE : ∀ e ∈ m.exports, e.index ∈ fieldTargets m) :
    (Convert.loweredExports m (nfi m) (ngi m)).Perm m.exports :=
  (loweredExports_perm_iff m hT).mpr hE

/-- The reordered module passes the export-order check. -/
theorem withFieldOrderExports_inFieldOrder (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    ExportsInFieldOrder (withFieldOrderExports m) :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.withFieldOrderExports_inFieldOrder m hT

theorem withFieldOrderExports_perm (m : Wasm.Module) (hT : (fieldTargets m).Nodup)
    (hE : ∀ e ∈ m.exports, e.index ∈ fieldTargets m) :
    (withFieldOrderExports m).exports.Perm m.exports :=
  loweredExports_perm m hT hE

/-- Reordering changes the module exactly when the check fails. -/
theorem withFieldOrderExports_eq_self_iff (m : Wasm.Module) :
    withFieldOrderExports m = m ↔ ExportsInFieldOrder m :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.withFieldOrderExports_eq_self_iff m

/-! ## Index-space bounds -/

/-- `fieldTargets m` up to reordering: all function targets, then all global targets, then the
zero-based memory targets (one per defined memory, without a memory-import offset). -/
theorem fieldTargets_perm (m : Wasm.Module) :
    (fieldTargets m).Perm
      ((List.range (nfi m + m.funcs.length)).map (fun n => ExternIdx.func ⟨Convert.idx n⟩) ++
        (List.range (ngi m + m.globals.length)).map
          (fun n => ExternIdx.global ⟨Convert.idx n⟩) ++
        (List.range m.memories.length).map (fun n => ExternIdx.memory ⟨Convert.idx n⟩)) :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.fieldTargets_perm m

/-- **No duplicate targets** exactly when the function, global and memory index spaces fit in
`2^32`. -/
theorem fieldTargets_nodup_iff (m : Wasm.Module) :
    (fieldTargets m).Nodup ↔
      nfi m + m.funcs.length ≤ 2 ^ 32 ∧ ngi m + m.globals.length ≤ 2 ^ 32 ∧
        m.memories.length ≤ 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.ExportOrder.fieldTargets_nodup_iff m

theorem fieldTargets_nodup_of_bounds (m : Wasm.Module) (hF : nfi m + m.funcs.length ≤ 2 ^ 32)
    (hG : ngi m + m.globals.length ≤ 2 ^ 32) (hM : m.memories.length ≤ 2 ^ 32) :
    (fieldTargets m).Nodup :=
  (fieldTargets_nodup_iff m).mpr ⟨hF, hG, hM⟩

theorem exportsInFieldOrder_iff_sorted_of_bounds (m : Wasm.Module)
    (hF : nfi m + m.funcs.length ≤ 2 ^ 32) (hG : ngi m + m.globals.length ≤ 2 ^ 32)
    (hM : m.memories.length ≤ 2 ^ 32) :
    ExportsInFieldOrder m ↔ (∀ e ∈ m.exports, e.index ∈ fieldTargets m) ∧
      m.exports.Pairwise fun a b => targetRank m a.index ≤ targetRank m b.index :=
  exportsInFieldOrder_iff_sorted m (fieldTargets_nodup_of_bounds m hF hG hM)

theorem loweredExports_perm_iff_of_bounds (m : Wasm.Module)
    (hF : nfi m + m.funcs.length ≤ 2 ^ 32) (hG : ngi m + m.globals.length ≤ 2 ^ 32)
    (hM : m.memories.length ≤ 2 ^ 32) :
    (Convert.loweredExports m (nfi m) (ngi m)).Perm m.exports ↔
      ∀ e ∈ m.exports, e.index ∈ fieldTargets m :=
  loweredExports_perm_iff m (fieldTargets_nodup_of_bounds m hF hG hM)

theorem withFieldOrderExports_inFieldOrder_of_bounds (m : Wasm.Module)
    (hF : nfi m + m.funcs.length ≤ 2 ^ 32) (hG : ngi m + m.globals.length ≤ 2 ^ 32)
    (hM : m.memories.length ≤ 2 ^ 32) :
    ExportsInFieldOrder (withFieldOrderExports m) :=
  withFieldOrderExports_inFieldOrder m (fieldTargets_nodup_of_bounds m hF hG hM)

theorem withFieldOrderExports_perm_of_bounds (m : Wasm.Module)
    (hF : nfi m + m.funcs.length ≤ 2 ^ 32) (hG : ngi m + m.globals.length ≤ 2 ^ 32)
    (hM : m.memories.length ≤ 2 ^ 32)
    (hE : ∀ e ∈ m.exports, e.index ∈ fieldTargets m) :
    (withFieldOrderExports m).exports.Perm m.exports :=
  withFieldOrderExports_perm m (fieldTargets_nodup_of_bounds m hF hG hM) hE

end Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
