module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests

private def mixed : List Row :=
  [(some "g_0", ⟨.i64, ⟨0, some 2⟩⟩), (none, ⟨.i32, ⟨1, none⟩⟩)]

example (b : BitVec 32) (n : String) := decompile mixed b n (by simp [mixed]; decide)

private def bad : List Row := [(none, ⟨.i32, ⟨2, some 1⟩⟩)]

example (b : BitVec 32) (n : String) : ¬(Validation.validate? (core bad b n)).isSome := by
  rw [validates_iff]
  simp [bad]; decide

-- Executable only: reject reversed limits and distinguish memory order in the AST.
#guard (Convert.decompile (core bad 0 "g")).toOption.isNone
#guard (Convert.decompile (core mixed 0x80000000 "g")).toOption == some (ast mixed 0x80000000 "g")
#guard ast mixed 0x80000000 "g" != ast mixed.reverse 0x80000000 "g"

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests
