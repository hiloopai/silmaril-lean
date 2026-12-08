module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportNormalize

@[expose] public section

/-! # Explicit export-order normalization: what it preserves

`withFieldOrderExports m` (`ExportOrder`) is `m` with its export section regrouped by target in
field order (imports, defined globals, defined functions). Normalization is the caller's
explicit choice to run the production pipeline on it; production `Convert` still rejects every
module that is not already in field order (`pipeline_ne_ok_of_not_inFieldOrder`).

**What normalization preserves.**
* Every non-export field, unconditionally (`sameExceptExports_withFieldOrderExports`); two
  modules are equal iff they agree there and on their export lists (`eq_iff_sameExceptExports`).
* The export list up to permutation (`withFieldOrderExports_perm_of_bounds`, `ExportOrder`), and,
  for each target, the order of the exports of that target (`withFieldOrderExports_filter`):
  only exports of **different** targets are reordered. Normalization is idempotent.
* It is the identity exactly on modules already in field order
  (`ExportOrder.withFieldOrderExports_eq_self_iff`), in particular on every existing pipeline
  fixed point (`normalizedRoundTrip_of_pipeline`).

**Bounds.** Permutation and stability take the representational bounds of `ExportOrder`:
`nfi m + m.funcs.length ≤ 2 ^ 32`, `ngi m + m.globals.length ≤ 2 ^ 32` and
`m.memories.length ≤ 2 ^ 32` (equivalent to
`(fieldTargets m).Nodup`, `fieldTargets_nodup_iff`), and every export must target an imported or
defined function or global, or a memory index below `m.memories.length`
(`∀ e ∈ m.exports, e.index ∈ fieldTargets m`). Exports of tables and tags, or of out-of-range
indices, are dropped by `loweredExports`, so such modules are excluded. The memory block of
`fieldTargets` is numbered from `0` and does not apply the offset of memory imports: it models
the supported domain without memory imports, not memory index semantics of arbitrary modules.
Outside that domain, target membership need not identify an actual defined memory (an imported
memory's index can coincide with a zero-based target). These are not derived from validation. No fuel premise appears anywhere.

**The round trip** (`NormalizedRoundTrip.spec`): if the production pipeline maps
`withFieldOrderExports m` to itself, its output `w` is in field order, agrees with `m` on every
non-export field, and has an export section that is a permutation of `m`'s; every
decoder-accepted encoding of `w` closes (`RoundTrip.BytesClosed`).

**Not claimed.** No semantic or observational equivalence: export order is observable (JS API),
and when `m` is not in field order, `w ≠ m` (`normalized_ne_of_not_inFieldOrder`). Round trips
that preserve the exact original export order remain open. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-! ## Preservation -/

/-- Normalization changes nothing but the export section. -/
theorem sameExceptExports_withFieldOrderExports (m : Wasm.Module) :
    SameExceptExports (withFieldOrderExports m) m := rfl

theorem eq_iff_sameExceptExports (m₁ m₂ : Wasm.Module) :
    m₁ = m₂ ↔ SameExceptExports m₁ m₂ ∧ m₁.exports = m₂.exports :=
  Proofs.Wasm.Wax.Full.Decompile.ExportNormalize.eq_iff m₁ m₂

/-- **Stability**: for each target, its exports keep their names and relative order. -/
theorem withFieldOrderExports_filter (m : Wasm.Module) (hF : nfi m + m.funcs.length ≤ 2 ^ 32)
    (hG : ngi m + m.globals.length ≤ 2 ^ 32) (hM : m.memories.length ≤ 2 ^ 32)
    (hE : ∀ e ∈ m.exports, e.index ∈ fieldTargets m)
    (x : ExternIdx) :
    (withFieldOrderExports m).exports.filter (fun e => e.index == x) =
      m.exports.filter fun e => e.index == x :=
  Proofs.Wasm.Wax.Full.Decompile.ExportNormalize.withFieldOrderExports_filter m
    (fieldTargets_nodup_of_bounds m hF hG hM) hE x

theorem withFieldOrderExports_idem (m : Wasm.Module) (hF : nfi m + m.funcs.length ≤ 2 ^ 32)
    (hG : ngi m + m.globals.length ≤ 2 ^ 32) (hM : m.memories.length ≤ 2 ^ 32) :
    withFieldOrderExports (withFieldOrderExports m) = withFieldOrderExports m :=
  Proofs.Wasm.Wax.Full.Decompile.ExportNormalize.withFieldOrderExports_idem m
    (fieldTargets_nodup_of_bounds m hF hG hM)

/-- When `m` is not in field order, normalization changes it. -/
theorem normalized_ne_of_not_inFieldOrder {m : Wasm.Module} (h : ¬ExportsInFieldOrder m) :
    withFieldOrderExports m ≠ m :=
  fun he => h ((withFieldOrderExports_eq_self_iff m).mp he)

/-! ## The production pipeline and field order -/

/-- The production pipeline succeeds only on modules in field order. -/
theorem exportsInFieldOrder_of_pipeline {m w : Wasm.Module} (h : pipeline m = .ok w) :
    ExportsInFieldOrder m :=
  let ⟨_, hd⟩ := Proofs.Wasm.Wax.Full.Decompile.ExportNormalize.decompile_of_pipeline h
  exportsInFieldOrder_of_decompile hd

theorem pipeline_ne_ok_of_not_inFieldOrder {m : Wasm.Module} (h : ¬ExportsInFieldOrder m)
    (w : Wasm.Module) : pipeline m ≠ .ok w :=
  fun hp => h (exportsInFieldOrder_of_pipeline hp)

/-! ## Normalized round trips -/

/-- Every pipeline fixed point is a normalized round trip, with identity normalization. -/
theorem normalizedRoundTrip_of_pipeline {m : Wasm.Module} (h : pipeline m = .ok m) :
    NormalizedRoundTrip m := by
  rw [NormalizedRoundTrip, (withFieldOrderExports_eq_self_iff m).mpr
    (exportsInFieldOrder_of_pipeline h)]
  exact h

/-- A normalized round trip from a fixed point `r` of the pipeline that `m` normalizes to. -/
theorem normalizedRoundTrip_of_eq {m r : Wasm.Module} (he : withFieldOrderExports m = r)
    (h : pipeline r = .ok r) : NormalizedRoundTrip m := by
  rw [NormalizedRoundTrip, he]
  exact h

/-- On modules in field order, a normalized round trip is a pipeline fixed point. -/
theorem normalizedRoundTrip_iff_of_inFieldOrder {m : Wasm.Module} (h : ExportsInFieldOrder m) :
    NormalizedRoundTrip m ↔ pipeline m = .ok m := by
  rw [NormalizedRoundTrip, (withFieldOrderExports_eq_self_iff m).mpr h]

/-- **What a normalized round trip gives**: an output in field order, equal to `m` except for
its export section, which is a permutation of `m`'s, and closed under every decoder-accepted
encoding. -/
theorem NormalizedRoundTrip.spec {m : Wasm.Module} (h : NormalizedRoundTrip m)
    (hF : nfi m + m.funcs.length ≤ 2 ^ 32) (hG : ngi m + m.globals.length ≤ 2 ^ 32)
    (hM : m.memories.length ≤ 2 ^ 32)
    (hE : ∀ e ∈ m.exports, e.index ∈ fieldTargets m) :
    ∃ w, pipeline (withFieldOrderExports m) = .ok w ∧ w = withFieldOrderExports m ∧
      ExportsInFieldOrder w ∧ SameExceptExports w m ∧ w.exports.Perm m.exports ∧
      BytesClosed w :=
  ⟨_, h, rfl, exportsInFieldOrder_of_pipeline h, rfl,
    withFieldOrderExports_perm_of_bounds m hF hG hM hE, bytesClosed_of_pipeline h⟩

end Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize
