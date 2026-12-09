module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: two exported constant functions

These `#guard`s run in the interpreter. They pin the production decompile → render text at
representative literal pairs. They are not proofs. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.TwoTests

meta section

open Silmaril.Wasm.Wax.Full

def text (b₁ b₂ : Int) : String :=
  match Convert.decompile (twoConstI32 (BitVec.ofInt 32 b₁) (BitVec.ofInt 32 b₂)) with
  | .ok a => (Render.render a).toOption.getD "render error"
  | .error _ => "decompile error"

#guard text 7 (-3) == twoConstText "7" "-3"
#guard text (-2147483648) 2147483647 == twoConstText "-2147483648" "2147483647"
#guard text 0 0 == twoConstText "0" "0"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.TwoTests
