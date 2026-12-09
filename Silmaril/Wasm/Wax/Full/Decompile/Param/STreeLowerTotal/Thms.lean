module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal.Driver

/-! # Located production lowering for every `STree`

The canonical two-parameter `i32` shell elaborates its located body to the exact typed
singleton using the production elaborator, including its fallback. The production lowering
lanes turn that singleton into `stTcode e`, and the module driver assembles the canonical
lowered module. The equation holds at every choice of source locations and every tree depth. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Production lowering on the canonical shell at arbitrary source locations. -/
theorem lowerModule_sTree_total (e : STree) (p : Module Loc)
    (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax])) :
    Lower.lowerModule p = .ok (oneFuncLowered .i32 (stTcode e)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerTotal.lowerModule e p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param
