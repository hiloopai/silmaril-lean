module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerGlobals.Defs

@[expose] public section

/-! # Pieces of the second field pass on the constant template

`exportRun` is the template function's `#[export = "run"]` attribute, as the decompiler writes it.
`isModuleIf` tests for a conditional text field; the pass's provenance is complete when it emits
none.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The template function's export attribute. -/
def exportRun : Attribute := Decompile.Convert.stringAttr "export" "run"

/-- Whether a text field is a conditional (`moduleIf`). -/
def isModuleIf : Target.Text.ModuleField → Bool
  | .moduleIf .. => true
  | _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param
