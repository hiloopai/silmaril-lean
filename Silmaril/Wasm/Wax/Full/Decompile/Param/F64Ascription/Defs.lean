module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSignedLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription

open Elab FloatSignedLocated

/-- A located signed float literal with an explicit WAX width. -/
def source (neg : Bool) (mag : String) (lo lop li lc : Loc) : Instr Loc :=
  .mk (.cast (signedFloatAt neg mag lo lop li) (.ascribed .f64)) lc {}

/-- The sign shares the magnitude's cell. The ascription gets the next cell. -/
def operand (neg : Bool) (mag : String) (lo lop li : Loc) (k : Cell) : TypedInstr :=
  if neg then .mk (.unOp ⟨.neg, lop⟩ (.mk (.float mag) ⟨#[k], li⟩ {})) ⟨#[k], lo⟩ {}
  else .mk (.float mag) ⟨#[k], lo⟩ {}

def typed (neg : Bool) (mag : String) (lo lop li lc : Loc) (k : Cell) : TypedInstr :=
  .mk (.cast (operand neg mag lo lop li k) (.ascribed .f64)) ⟨#[k + 1], lc⟩ {}

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription
