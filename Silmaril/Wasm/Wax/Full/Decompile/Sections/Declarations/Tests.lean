module

import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Tests

private def ms : List Wasm.MemoryType := [⟨.i32, ⟨0, none⟩⟩, ⟨.i64, ⟨1, some 3⟩⟩]
private def gs : List Cell := [⟨false, 0x80000000⟩, ⟨true, 0xffffffff⟩, ⟨false, 64⟩]

example : RoundTrip.pipeline (core ms gs) = .ok (core ms gs) := by
  apply (pipeline_iff ms gs).mpr
  simp [ms]; decide

-- An invalid maximum fails even with a nonempty, independently readable global tail.
example : ¬ RoundTrip.pipeline (core [⟨.i32, ⟨2, some 1⟩⟩] gs) =
    .ok (core [⟨.i32, ⟨2, some 1⟩⟩] gs) := by
  rw [pipeline_iff]
  simp; decide

open Silmaril.Wasm.Binaryen.Exe

-- An empty-name custom section and a padded memory count disappear on re-encoding.
private def extended : ByteArray := ⟨(header ++
  [0, 1, 0, 5, 7, 0x82, 0, 0, 0, 5, 1, 3, 6, 21, 3,
   0x7f, 0, 0x41, 0x80, 0x80, 0x80, 0x80, 0x78, 0x0b,
   0x7f, 1, 0x41, 0x7f, 0x0b, 0x7f, 0, 0x41, 0xc0, 0, 0x0b]).toArray⟩

#guard extended.data.toList != bytes ms gs
#guard Wasm.Binary.Core.canonical? extended == some (bytes ms gs)
#guard (do
  let d ← (Convert.decompileBytes extended).toOption
  let s ← (Render.render d).toOption
  let p ← (parseBytes s.toUTF8).toOption
  let m ← (RoundTrip.compileCore p).toOption
  return Bridge.moduleEq m (core ms gs) && (encodeModule? m).toOption == some (bytes ms gs)) == some true

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Tests
