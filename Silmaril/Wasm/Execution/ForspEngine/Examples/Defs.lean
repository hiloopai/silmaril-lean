module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs

/-! # Core words for the Forsp engine examples -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForspEngine.Examples

open ForthEngine

/-- Slots 0–3 use the selected arithmetic module. Slots 4–5 share a mutable
cell array in a second instance. Arguments and results are deepest first. -/
def table : Words.Table := Providers.table ++ Device.table

end Silmaril.Wasm.Execution.ForspEngine.Examples
