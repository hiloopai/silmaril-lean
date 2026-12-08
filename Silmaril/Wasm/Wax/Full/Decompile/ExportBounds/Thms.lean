module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportBounds.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize.Thms
public import Silmaril.Wasm.Binary.Core.DecodeSound
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportBounds

@[expose] public section

/-! # Export-index premises for decoded modules

`ExportOrder` and `ExportNormalize` state their permutation, stability and idempotence results
under two premises on a module `m`:
* **capacity**: `nfi m + m.funcs.length ≤ 2 ^ 32`, `ngi m + m.globals.length ≤ 2 ^ 32` and
  `m.memories.length ≤ 2 ^ 32` (exactly `(fieldTargets m).Nodup`);
* **targets**: every export targets an element of `fieldTargets m`.

This topic discharges them for modules read by the production decoder, keeping decoding and
validation apart.

**Decoding alone gives capacity** (`decode_bounds`), with no size, validation or fuel premise.
Every section's byte length is a `u32` (`Section`), and each import, global and code entry takes
at least two bytes, so imports, globals and function bodies each number below `2 ^ 31`; each
memory entry takes at least one byte, so memories number below `2 ^ 32`.

**Decoding does not give targets.** The decoder reads export indices of all five kinds with no
range check (`readExport`): an export of a function that does not exist, or of a table, memory or
tag, decodes (`ExportBounds.Tests`).

**Validation gives target ranges** (`exportTargets_of_valid`): `Validation.ModuleOk`'s
`ExportOk` places a function export below `nfi m + m.funcs.length`, a global export below
`ngi m + m.globals.length` and a memory export below `nmi m + m.memories.length`. For a valid
module without memory imports (`nmi m = 0`), the target premise holds **exactly** when every
export is a function, global or memory export (`exportTargets_iff_of_valid`,
`FieldKindExports`); table and tag exports are valid, but have no field to carry them. Those are
the additional premises: one about kinds, and one excluding memory imports (which
`Convert.decompile` rejects), neither about counts or ranges.

**Composition** (`normalize_of_decode`, `NormalizedRoundTrip.spec_of_decode`): for a decoded,
valid module without memory imports whose exports are all function, global or memory exports,
the `ExportNormalize` results hold with no other premise (`spec_of_decode` still assumes
`NormalizedRoundTrip`). Normalization is unchanged: it is explicit, reorders only exports of
different targets, and does not preserve the original export order; nothing here claims it
does. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportBounds

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
open Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/-! ## Decoding alone -/

/-- **Capacity from decoding**: the function, global and defined-memory index spaces of a
decoded module fit in `2 ^ 32`. -/
theorem decode_bounds {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.Decode.decodeModule b = .ok m) :
    nfi m + m.funcs.length ≤ 2 ^ 32 ∧ ngi m + m.globals.length ≤ 2 ^ 32 ∧
      m.memories.length ≤ 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.ExportBounds.decode_bounds h

theorem fieldTargets_nodup_of_decode {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.Decode.decodeModule b = .ok m) : (fieldTargets m).Nodup :=
  fieldTargets_nodup_of_bounds m (decode_bounds h).1 (decode_bounds h).2.1 (decode_bounds h).2.2

/-! ## Field targets and validation -/

/-- The field targets: function indices below `nfi m + m.funcs.length`, global indices below
`ngi m + m.globals.length` and memory indices below `m.memories.length`, reduced by
`Convert.idx`. -/
theorem mem_fieldTargets_iff (m : Wasm.Module) (x : ExternIdx) :
    x ∈ fieldTargets m ↔
      (∃ n < nfi m + m.funcs.length, x = .func ⟨Convert.idx n⟩) ∨
        (∃ n < ngi m + m.globals.length, x = .global ⟨Convert.idx n⟩) ∨
        (∃ n < m.memories.length, x = .memory ⟨Convert.idx n⟩) :=
  Proofs.Wasm.Wax.Full.Decompile.ExportBounds.mem_fieldTargets_iff m x

/-- **Target ranges from validation**: in a valid module without memory imports, every function,
global or memory export targets a field. -/
theorem exportTargets_of_valid {m : Wasm.Module} (hv : Validation.ModuleValid m)
    (hk : FieldKindExports m) (hmi : nmi m = 0) : ∀ e ∈ m.exports, e.index ∈ fieldTargets m :=
  let ⟨_, hv⟩ := hv
  Proofs.Wasm.Wax.Full.Decompile.ExportBounds.exportTargets_of_valid hv hk hmi

/-- For a valid module without memory imports the target premise is exactly the kind
condition. -/
theorem exportTargets_iff_of_valid {m : Wasm.Module} (hv : Validation.ModuleValid m)
    (hmi : nmi m = 0) :
    (∀ e ∈ m.exports, e.index ∈ fieldTargets m) ↔ FieldKindExports m :=
  ⟨fun h e he => Proofs.Wasm.Wax.Full.Decompile.ExportBounds.isFieldKind_of_mem (h e he),
    fun hk => exportTargets_of_valid hv hk hmi⟩

/-! ## Normalization of decoded modules -/

/-- For a decoded, valid module without memory imports and with only function, global and memory
exports, normalization permutes the exports, keeps each target's exports in order, is idempotent
and reaches field order. -/
theorem normalize_of_decode {b : ByteArray} {m : Wasm.Module}
    (hd : Binary.Core.Decode.decodeModule b = .ok m) (hv : Validation.ModuleValid m)
    (hk : FieldKindExports m) (hmi : nmi m = 0) :
    (withFieldOrderExports m).exports.Perm m.exports ∧
      (∀ x, (withFieldOrderExports m).exports.filter (fun e => e.index == x) =
        m.exports.filter fun e => e.index == x) ∧
      withFieldOrderExports (withFieldOrderExports m) = withFieldOrderExports m ∧
      ExportsInFieldOrder (withFieldOrderExports m) :=
  have hF := (decode_bounds hd).1
  have hG := (decode_bounds hd).2.1
  have hM := (decode_bounds hd).2.2
  have hE := exportTargets_of_valid hv hk hmi
  ⟨withFieldOrderExports_perm_of_bounds m hF hG hM hE, withFieldOrderExports_filter m hF hG hM hE,
    withFieldOrderExports_idem m hF hG hM,
    withFieldOrderExports_inFieldOrder_of_bounds m hF hG hM⟩

/-- `NormalizedRoundTrip.spec` for a decoded, valid module without memory imports and with only
function, global and memory exports: no bound or target premise remains. -/
theorem NormalizedRoundTrip.spec_of_decode {b : ByteArray} {m : Wasm.Module}
    (h : NormalizedRoundTrip m) (hd : Binary.Core.Decode.decodeModule b = .ok m)
    (hv : Validation.ModuleValid m) (hk : FieldKindExports m) (hmi : nmi m = 0) :
    ∃ w, pipeline (withFieldOrderExports m) = .ok w ∧ w = withFieldOrderExports m ∧
      ExportsInFieldOrder w ∧ SameExceptExports w m ∧ w.exports.Perm m.exports ∧
      BytesClosed w :=
  h.spec (decode_bounds hd).1 (decode_bounds hd).2.1 (decode_bounds hd).2.2
    (exportTargets_of_valid hv hk hmi)

end Silmaril.Wasm.Wax.Full.Decompile.ExportBounds
