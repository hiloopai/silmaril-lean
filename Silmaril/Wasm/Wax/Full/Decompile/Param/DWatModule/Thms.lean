module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatModule

/-! # The source-WAT read-back of Wax's declared-local `.plain` text, and the WAT image

This is the module step of the declared-local text read-back (`DWatText`, #8720). It composes
the layout (`DWatLayout`) and the reader (`DWatLex`) into production `CoreWat.textCore`.

**The parse** (`parseSupported_dDoc`). Production `parseSupported?` reads the document `dDoc f`
as exactly `dMod f`. The canonical parser rejects it (a bare document, not one
`(module …)`), so this goes through the `Source.module?` fallback:
* **Fields.** The type field `$t_0`, then the function field.
* **The function field** (`Source.func?`):
  * the header splits off the declared locals `(local $x_k T)`, for any number of them;
  * each local reads as `(T, x_k)`;
  * the type use `(type $t_0)` binds `x_0`, `x_1`;
  * the body is read in the context `x_0, …, x_{nl+1}`, with `local.get`/`local.set $x_k`
    resolved to `k`, and gives exactly the Core code `dCode f`.
* **Contexts.** The hint pass and the first pass both assemble the same context. It is well
  formed because the local names are distinct.
* **Build.** The declarations build `dMod f` (`DResolve.dMod_eq`).

**Named-WAT reader success** (`textCore_renderModule_dLowered`). For every `DFn`, whatever text
Wax's native printer returns on `dLowered f` (it succeeds, `DWatLayout`), production
`CoreWat.textCore` reads it as exactly `dMod f`.

**Not here.** Composing this with `compileWat` (#9402's `compileWat_render_d`) into the full
decompile → render → `compileWat` → `textCore` image is a separate small follow-up.

This is structural text read-back of the declared-local family only. It is not validation or
semantics, and it says nothing about other Wax images or arbitrary input text.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat

/-- **The parse** of the declared-local document. -/
theorem parseSupported_dDoc (f : DFn) : parseSupported? (dDoc f) = some (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule.parseSupported_d f

/-- **Named-WAT reader success** on the native printer's text, with exact Core recovery. -/
theorem textCore_renderModule_dLowered (f : DFn) {s : String}
    (hs : Wat.renderModule .plain (dLowered f) = .ok s) :
    CoreWat.textCore s = some (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule.textCore_renderModule_dLowered f hs

end Silmaril.Wasm.Wax.Full.Decompile.Param
