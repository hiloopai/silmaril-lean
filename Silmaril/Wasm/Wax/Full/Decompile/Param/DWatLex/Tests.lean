module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
meta import Silmaril.Formats.SExp.EncodingWatFullLexer

/-! # Executable regression tests: reading the declared-local text

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `DWatLex.sexpWatFullExec_renderModule_dLowered`.
* The production reader reads the native printer's text as `dDoc f` for samples with zero, two
  and six declared locals. Six `i64` locals take two lines.
* Splitting the same items differently (one per line) gives the same document.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLexTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding.Wat

def f0 : DFn :=
  ⟨.i64, 0, [(⟨0, by decide⟩, .bin .mul (.param 0) (.param 1))], ⟨0, by decide⟩, by decide,
    by decide⟩

def f2 : DFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1)), (⟨3, by decide⟩, .param 0)],
    ⟨3, by decide⟩, by decide, by decide⟩

def f6 : DFn :=
  ⟨.i64, 6, [(⟨7, by decide⟩, .bin .sub (.param 1) (.param 0))], ⟨7, by decide⟩, by decide,
    by decide⟩

def readsDoc (f : DFn) : Bool :=
  match Wat.renderModule .plain (dLowered f) with
  | .ok s => sexpWatFullExec? .core3 s == some (dDoc f)
  | .error _ => false

#guard readsDoc f0
#guard readsDoc f2
#guard readsDoc f6
#guard sexpWatFullExec? .core3 (dWatText f6 ((dLocalItems f6).map ([·]))) == some (dDoc f6)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLexTests
