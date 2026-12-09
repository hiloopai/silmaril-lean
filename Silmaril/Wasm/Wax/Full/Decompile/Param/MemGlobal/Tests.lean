module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests

private def rows : List Row :=
  [(some "g_0", ⟨.i64, ⟨2, some 9⟩⟩), (none, ⟨.i32, ⟨1, none⟩⟩)]

-- The first memory and the global share a symbolic name, but not an index space.
example := readback rows (some "g_0") 0x80000000 "out"

-- Executable only: decompile assigns canonical names; exercise the entire source path.
private meta def cycle (rs : List Row) (b : BitVec 32) (n : String) : Bool :=
  let m := core rs b n
  match RoundTrip.pipeline m with
  | .ok w => Bridge.moduleEq w m
  | .error _ => false

#guard cycle rows 0x80000000 "out"
#guard cycle rows.reverse 0x7fffffff "g\"0"
#guard cycle [] 0 "out"

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests
