module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalLower.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests

private def mixed : List Row :=
  [(some "g_0", ⟨.i64, ⟨2, some 9⟩⟩), (none, ⟨.i32, ⟨1, none⟩⟩)]

example (b : BitVec 32) (n : String) := pipeline mixed b n (by simp [mixed]; decide)
example := parsed [] 0x80000000 "" (by simp)

private def bad : List Row := [(none, ⟨.i32, ⟨2, some 1⟩⟩)]

example (b : BitVec 32) (n : String) : RoundTrip.pipeline (core bad b n) ≠ .ok (core bad b n) := by
  rw [Ne, pipeline_iff]
  simp [bad]; decide

-- Executable only: move all locations before compilation, without losing the export.
private meta def shifted (rs : List Row) (b : BitVec 32) (n : String) : Bool := (do
  let m := core rs b n
  let d ← (Convert.decompile m).toOption
  let s ← (Render.render d).toOption
  let p ← (parseString ("\n\n" ++ s)).toOption
  let w ← (RoundTrip.compileCore p).toOption
  return p != d && relocModule Loc.dummy p == d && Bridge.moduleEq w m
  : Option Bool).getD false

#guard shifted mixed 0x80000000 "λ\n\"\\"
#guard shifted mixed.reverse 0x7fffffff ""

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests
