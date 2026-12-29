module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFieldReloc.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-! Typed-tree lowering interface for the rotation-free operator-tree profile.

The lane list is the production registry `Lower.lanesWith L`. The structural theorem consumes the
typed-body map result and derives the surrounding `lowerFuncWith` result, with no premise that
mentions `lowerFuncWith` itself. -/

end Silmaril.Wasm.Wax.Full.Decompile.Param
