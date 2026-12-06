module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: several exported constant functions

These `#guard`s run in the interpreter. They are not proofs. They check that the production
decompiler returns `manyConstAst` for small lists, comparing `Repr` output, and that a module
with duplicate export names is rejected as invalid. That is why the theorem assumes distinct
names. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ManyTests

meta section

open Silmaril.Wasm.Wax.Full

def agrees (fs : List (String × BitVec 32)) : Bool :=
  match Convert.decompile (manyConstI32 fs) with
  | .ok a => toString (repr a) == toString (repr (manyConstAst fs))
  | .error _ => false

def rejectedInvalid (fs : List (String × BitVec 32)) : Bool :=
  match Convert.decompile (manyConstI32 fs) with
  | .error (.input .invalid) => true
  | _ => false

#guard agrees []
#guard agrees [("run", 7#32)]
#guard agrees [("x", 1#32), ("y", BitVec.ofInt 32 (-2)), ("z", 0#32), ("w", 0x7FFFFFFF#32)]
#guard rejectedInvalid [("x", 1#32), ("x", 2#32)]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ManyTests
