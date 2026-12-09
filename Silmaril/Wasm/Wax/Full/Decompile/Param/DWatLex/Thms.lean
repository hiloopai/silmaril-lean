module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLex

/-! # The production reader brackets Wax's declared-local `.plain` text into its document

This is the lexing and bracketing step of the declared-local text read-back (`DWatText`, #8720).
It makes no `parseSupported?` or module claim.

**The statement** (`sexpWatFullExec_dWatText`). Take any chunking of the local items into
non-empty lines (`chunks.flatten = dLocalItems f`). The production reader
`sexpWatFullExec? .core3`, as `CoreWat.textCore` runs it, reads `dWatText f chunks` as exactly
`dDoc f`, the same document for every chunking. With the layout step (`DWatLayout`),
`sexpWatFullExec_renderModule_dLowered` states it for whatever text Wax's native printer returns
on `dLowered f`. There is no premise beyond `DFn`'s own bound.

**How.** It reuses `KTreesWatLex`'s pieces for the full lexer:
* The type field and both head lines are fixed text for each width.
* A chunk line is two spaces, its `(local $x_k T)` items separated by single spaces, then a
  newline. Whitespace gives no tokens, so the tokens do not depend on the chunking.
* Any string chunking of the items is the image of an index chunking (`chunks_of_map`).
* The tokens bracket to the trees by `OpTreeWaxLex.brackets_elems`. The full lexer's tree is
  `sexpWatFullExec?`'s answer because the WAT grammar is functional.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding.Wat

/-- **The production reader on the declared-local text, for every chunking.** -/
theorem sexpWatFullExec_dWatText (f : DFn) (chunks : List (List String))
    (hflat : chunks.flatten = dLocalItems f) (hne : ∀ c ∈ chunks, c ≠ []) :
    sexpWatFullExec? .core3 (dWatText f chunks) = some (dDoc f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DWatLex.sexpWatFullExec_dWatText f chunks hflat hne

/-- **The same for whatever text the native printer returns on `dLowered f`.** -/
theorem sexpWatFullExec_renderModule_dLowered (f : DFn) {s : String}
    (hs : Wat.renderModule .plain (dLowered f) = .ok s) :
    sexpWatFullExec? .core3 s = some (dDoc f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DWatLex.sexpWatFullExec_renderModule_dLowered f hs

end Silmaril.Wasm.Wax.Full.Decompile.Param
