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
  (`loweredExports_perm_iff`). Exports of tables, memories and tags, and exports of indices
  beyond the imported and defined functions and globals, are not in `fieldTargets m`: they are
  dropped by `loweredExports`, so such modules are excluded by the hypothesis.
* **Representative.** Under the same hypotheses `withFieldOrderExports m` passes the check and its
  export section is a permutation of `m`'s (`withFieldOrderExports_inFieldOrder`,
  `withFieldOrderExports_perm`). It is a different Core module exactly when `m` fails the check
  (`withFieldOrderExports_eq_self_iff`). No general byte-level statement is made: different
  encoder outputs are shown only for the concrete `b = 7` example in `ExportOrder.Tests`. No
  semantic or observational equivalence between the two is claimed. Passing the export check
  does not make `decompile` succeed: its other checks (input validation, imported start
  function, memories, tables, data, element segments, tags, unsupported instructions) still
  apply.

`(fieldTargets m).Nodup` is a hypothesis here, decided on concrete modules. The expected reason it
holds in general is that `Convert.idx` reduces modulo `2^32`, so it should follow when the
function and global index spaces fit in `2^32`; that lemma is not proved here and is a target for
a follow-up. -/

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

end Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
