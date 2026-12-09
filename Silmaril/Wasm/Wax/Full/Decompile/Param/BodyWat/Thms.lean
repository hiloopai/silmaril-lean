module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWat.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodyWat

/-! # The named-locals shell with any WAT body: layout, reader and read-back

`DWatLayout`, `DWatLex` and `DWatModule` restated for any `WatBody` (`BodyWat.Defs`): any body
with flat printer lines, pre-layout-fixed, non-empty, atom tokens free of type hints, and a
`Source.expr?` read to its Core code. The module shell is `DFn`'s and `LFn`'s.

* **Layout** (`renderModule_bLowered`). Wax's native printer succeeds on `bLowered b`. Its text
  is `bWatText b chunks` for some chunking of the `(local $x_k T)` items.
* **Reader** (`sexpWatFullExec_bWatText`). For every such chunking, the production reader reads
  that text as exactly `bDoc b`.
* **Parse** (`parseSupported_bDoc`). The `Source.module?` fallback reads `bDoc b` as exactly
  `bCore b`.
* **Read-back** (`textCore_renderModule_bLowered`). Production `CoreWat.textCore` reads whatever
  text the native printer returns on `bLowered b` as exactly `bCore b`.

**`DFn` is an instance.** `BodyWat.dBody f` (in the proof module) packages the declared-local
body. Its shell and module are `dLowered f` and `dMod f`, and the tests run on it. `LFn` is
instantiated separately, from its body lemmas (`LTreeWatBody`).

This is structural text read-back for one named-locals function; it is not
validation or semantics, and it is not a claim about arbitrary input text.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding.Wat

/-- **Layout**: the native printer's text, by chunks of the local items. -/
theorem renderModule_bLowered (b : WatBody) :
    ∃ chunks : List (List String), chunks.flatten = bLocalItems b ∧
      (∀ ch ∈ chunks, ch ≠ []) ∧
      Wat.renderModule .plain (bLowered b) = .ok (bWatText b chunks) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat.renderModule_bLowered b

/-- **Reader**: the production reader reads the text as `bDoc b`, for every chunking. -/
theorem sexpWatFullExec_bWatText (b : WatBody) (chunks : List (List String))
    (hflat : chunks.flatten = bLocalItems b) (hne : ∀ c ∈ chunks, c ≠ []) :
    sexpWatFullExec? .core3 (bWatText b chunks) = some (bDoc b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat.sexpWatFullExec_bWatText b chunks hflat hne

/-- **Parse**: `parseSupported?` reads the document as exactly `bCore b`. -/
theorem parseSupported_bDoc (b : WatBody) : parseSupported? (bDoc b) = some (bCore b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat.parseSupported_b b

/-- **Read-back**: `CoreWat.textCore` reads the native printer's text as exactly `bCore b`. -/
theorem textCore_renderModule_bLowered (b : WatBody) {s : String}
    (hs : Wat.renderModule .plain (bLowered b) = .ok s) :
    CoreWat.textCore s = some (bCore b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat.textCore_renderModule_bLowered b hs

end Silmaril.Wasm.Wax.Full.Decompile.Param
