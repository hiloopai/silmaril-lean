module

import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Tests

open Silmaril.Wasm.Binaryen.Exe (encodeModule?)

private def ms : List Wasm.MemoryType := [⟨.i32, ⟨0, none⟩⟩, ⟨.i64, ⟨1, some 3⟩⟩]
private def slots (last : String) : List Slot :=
  [⟨⟨false, 0⟩, none⟩, ⟨⟨true, 0x80000000⟩, some ""⟩,
   ⟨⟨true, 64⟩, none⟩, ⟨⟨false, 0xffffffff⟩, some last⟩]
private def gs := slots "λ\n\""
private def m := exportCore ms gs

-- The two private slots consume global indices. Memory indices are independent.
#guard match m.exports with
  | [⟨a, .global i⟩, ⟨b, .global j⟩] =>
    a == "" && i.toNat == 1 && b == "λ\n\"" && j.toNat == 3
  | _ => false

-- A trailing custom section with an empty name disappears on canonicalization.
private def bs := exportBytes ms gs
private def extended : ByteArray := ⟨(bs ++ [0, 1, 0]).toArray⟩

#guard (encodeModule? m).toOption == some bs
#guard extended.data.toList != bs && Wasm.Binary.Core.canonical? extended == some bs
private def readback (b : ByteArray) : Option Bool := do
  let d ← (Convert.decompileBytes b).toOption
  let s ← (Render.render d).toOption
  let p ← (parseBytes s.toUTF8).toOption
  let result ← (RoundTrip.compileCore p).toOption
  return Bridge.moduleEq result m && (encodeModule? result).toOption == some bs

#guard readback ⟨bs.toArray⟩ == some true
#guard readback extended == some true

-- Duplicate names fail validation. Reversing distinct exports passes validation but
-- cannot be reproduced by the decompiler's inline attributes.
#guard match Convert.decompile (exportCore ms (slots "")) with
  | .error (.input .invalid) => true
  | _ => false

private def reversed : Wasm.Module := { m with exports := m.exports.reverse }

#guard (Validation.validate? reversed).isSome
#guard match Convert.decompile reversed with
  | .error (.outOfDomain "export order not reproducible by field order") => true
  | _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Tests
