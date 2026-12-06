module

meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.Tests

meta section

open Silmaril.Wasm.Wax.Full

private def stringToken (bytes : List UInt8) : Option (List UInt8) :=
  match lex (Render.stringLit bytes).toUTF8 with
  | .ok ts =>
    match ts.toList with
    | [⟨.string bs, _⟩, ⟨.eof, _⟩] => some bs
    | _ => none
  | .error _ => none

#guard stringToken [] == some []
#guard stringToken [0x22] == some [0x22]
#guard stringToken [0x5C] == some [0x5C]
#guard stringToken [0x00, 0x09, 0x0A, 0x0D, 0x7F] == some [0x00, 0x09, 0x0A, 0x0D, 0x7F]
#guard stringToken [0xC3, 0xA9, 0xE2, 0x82, 0xAC] == some [0xC3, 0xA9, 0xE2, 0x82, 0xAC]
#guard (hexBody [0x00, 0x22, 0x5C, 0xFF]).length == 16

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.Tests
