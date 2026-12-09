module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalText.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests

-- Bad limits are not a source parser error. No claim that validation accepts them.
example (b : BitVec 32) := text [(none, ⟨.i32, ⟨2, some 1⟩⟩)] b ""

private meta def rows : List Row := List.replicate 10 (none, ⟨.i32, ⟨0, none⟩⟩) ++
  [(some "ignored", ⟨.i64, ⟨1, some 2⟩⟩)]

-- Executable only: cross m_9 → m_10, keep the parser spans, and check escaping.
private meta def check (b : BitVec 32) (n : String) : Bool :=
  match RoundTrip.sourcePrefix (core rows b n) with
  | .ok p => p != ast rows b n && relocModule Loc.dummy p == ast rows b n
  | .error _ => false

#guard check 0x80000000 "λ\n\"\\"
#guard check 0x7fffffff ""

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Tests
