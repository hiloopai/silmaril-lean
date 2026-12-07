module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Thms

@[expose] public section

/-! # The production pipeline on rotation-free `BTree` modules

`pipeline_bt` proves that production `RoundTrip.pipeline` (decompile, render, parse, lower,
resolve, Core projection) returns `bMod t e` itself, for every rotation-free `BTree` within the
shared fuel bound. It composes:
* `pipeline_bt_of` (#9451): the source prefix (`roundTrip_sourcePrefix_noRot`), production
  lowering of the read-back module, and the exact Core resolver `resolveToCore_btLowered`;
* `lowerBT_of` (`BTreeLowerAt`), which discharges `pipeline_bt_of`'s lowering premise
  `Task.lowerBT`.

**Premises:** `e.NoRot`, and the shared bound `e.depth + 2 ≤ Lower.dispatchFuel`, which covers
both production dispatchers. The bound is real, so this is not an unbounded round trip.

**Not claimed:** semantics, bytes, multi-function modules, other `ETree` constructors. The round
trip is structural, through production's own stages. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production pipeline returns the module**, for every rotation-free `BTree` within the
shared bound. -/
theorem pipeline_bt (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) :
    RoundTrip.pipeline (bMod t e) = .ok (bMod t e) :=
  pipeline_bt_of t e hr (lowerBT_of t e hr hd)

/-- **Kernel-checked instances**: the representatives with a bare block as a right operand
(`bRight`), a bare block as the whole body (`bBody`), and a nested bare block heading a
parenthesized chain (`bRep`) round-trip through the production pipeline. -/
theorem pipeline_bt_representatives :
    RoundTrip.pipeline (bMod .i64 bRight) = .ok (bMod .i64 bRight) ∧
    RoundTrip.pipeline (bMod .i32 bBody) = .ok (bMod .i32 bBody) ∧
    RoundTrip.pipeline (bMod .i32 bRep) = .ok (bMod .i32 bRep) :=
  ⟨pipeline_bt _ _ (by decide) (by decide), pipeline_bt _ _ (by decide) (by decide),
    pipeline_bt _ _ (by decide) (by decide)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
