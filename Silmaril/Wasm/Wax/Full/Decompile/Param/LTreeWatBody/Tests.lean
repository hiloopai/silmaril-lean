module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSource

/-! # Executable regression tests: the `LFn` WAT body

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs. On a
sample whose trees read declared locals (`x_2`, `x_3`), as operands and as the value:
* the printed body's word atoms are `lToks f`;
* `Source.expr?`, in the context `x_0, …, x_3`, reads them as `lBodyCode f`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeWatBodyTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- `x_2 = x_0 + x_1; x_3 = x_2 * x_0; value x_3 - x_2`. -/
def f2 : LFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩)),
    (⟨3, by decide⟩, .bin .mul (.local ⟨2, by decide⟩) (.local ⟨0, by decide⟩))],
    .bin .sub (.local ⟨3, by decide⟩) (.local ⟨2, by decide⟩), by decide⟩

def ctx : IdCtx := { locals := (List.range 4).map fun j => some (Convert.localName j) }

#guard flatAtoms dWords (lTcode f2) == lToks f2
#guard (Source.expr? ctx (lToks f2)).map (reprStr ·.val) == some (reprStr (lBodyCode f2))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeWatBodyTests
