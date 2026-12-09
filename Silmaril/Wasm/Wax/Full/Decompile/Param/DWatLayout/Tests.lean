module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Defs

/-! # Executable regression tests: the declared-local layout

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `DWatLayout.renderModule_dLowered`.
* With no declared locals, the printer's text is `dWatText f []`.
* With two declared locals, it is one chunk: both items on one line.
* With six declared locals at `i64`, it is two chunks, `x_2 … x_5` then `x_6 x_7`, because the
  greedy fill reaches the margin.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayoutTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def f0 : DFn :=
  ⟨.i64, 0, [(⟨0, by decide⟩, .bin .mul (.param 0) (.param 1))], ⟨0, by decide⟩, by decide,
    by decide⟩

def f2 : DFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1)), (⟨3, by decide⟩, .param 0)],
    ⟨3, by decide⟩, by decide, by decide⟩

def f6 : DFn :=
  ⟨.i64, 6, [(⟨7, by decide⟩, .bin .sub (.param 1) (.param 0))], ⟨7, by decide⟩, by decide,
    by decide⟩

#guard (Wat.renderModule .plain (dLowered f0)).toOption == some (dWatText f0 [])
#guard (Wat.renderModule .plain (dLowered f2)).toOption == some (dWatText f2 [dLocalItems f2])
#guard (Wat.renderModule .plain (dLowered f6)).toOption ==
  some (dWatText f6 [(dLocalItems f6).take 4, (dLocalItems f6).drop 4])

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayoutTests
