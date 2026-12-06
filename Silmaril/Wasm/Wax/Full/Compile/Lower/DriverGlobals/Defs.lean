module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # Fields the globals pass does not touch -/

namespace Silmaril.Wasm.Wax.Full.Lower.DriverGlobals

open Silmaril.Wasm.Wax.Full

/-- A field the globals pass leaves the environment and definitions alone for. -/
def Inert : ModuleField Loc → Prop
  | .type_ _ => True
  | .func .. => True
  | _ => False

end Silmaril.Wasm.Wax.Full.Lower.DriverGlobals
