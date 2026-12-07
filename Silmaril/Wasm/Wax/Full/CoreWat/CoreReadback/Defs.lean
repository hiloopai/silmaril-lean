module

public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

@[expose] public section

/-! # Canonical Core WAT emitted from Wax source

`bridgeWat src` is the canonical Core WAT text of a Wax source:
1. the production source → Core projection `bridgeProjection src` (the front end, then
   `Decompile.RoundTrip.compileCore`: lowering, resolution, `Bridge.toCoreModule`);
2. the canonical syntax tree `moduleSyntax?`;
3. the canonical renderer `renderWatDocument?`.

It is **not** `Pipeline.compileWat`, which prints Wax's own WAT through `Wax.Full.Wat.renderModule`.
The two printers are never equated here.
-/

namespace Silmaril.Wasm.Wax.Full.CoreWat

open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat

/-- The canonical Core WAT text of a Wax source, through its production Core projection. -/
def bridgeWat (src : String) : Option String :=
  (bridgeProjection src).toOption.bind fun m => (moduleSyntax? m).bind renderWatDocument?

end Silmaril.Wasm.Wax.Full.CoreWat
