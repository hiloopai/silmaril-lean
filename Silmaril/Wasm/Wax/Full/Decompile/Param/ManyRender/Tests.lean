module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs

/-! # Executable regression tests: rendering several exported constant functions

These `#guard`s run in the interpreter. They are not proofs. For small lists they check that
decompile followed by render gives `manyConstText`, including export names with a quote, a
backslash and a non-ASCII character, whose bytes `Render.stringLit` escapes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRenderTests

meta section

open Silmaril.Wasm.Wax.Full

def text (fs : List (String × BitVec 32)) : String :=
  match Convert.decompile (manyConstI32 fs) with
  | .ok a => (Render.render a).toOption.getD "render error"
  | .error _ => "decompile error"

#guard text [("x", 1#32), ("y", BitVec.ofInt 32 (-2))] == manyConstText [("x", 1#32), ("y", BitVec.ofInt 32 (-2))]
#guard text [("q\"x", 0#32), ("a\\b", 5#32), ("é", 9#32)] ==
  manyConstText [("q\"x", 0#32), ("a\\b", 5#32), ("é", 9#32)]
#guard (text [("q\"x", 0#32)]).contains '\\'

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRenderTests
