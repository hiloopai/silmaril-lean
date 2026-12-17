module

import Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription.Tests

/-- No parameters, exports, locals, assignments or return instruction. -/
private meta def exampleModule (wide : Bool) : Wasm.Module :=
  let body := if wide then [Wasm.Instr.floatConst .f64 0, .convert .demote]
    else [.floatConst .f32 0]
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.float .f32)]⟩⟩]⟩]
    funcs := [⟨⟨Convert.idx 0⟩, [], body⟩] }

private meta def checkSource (text : String) (expected : Wasm.Module) : Option ByteArray := do
  let m ← (parseString text).toOption
  let n ← (parseBytes text.toUTF8).toOption
  guard (m == n)
  let w ← (RoundTrip.compileCore m).toOption
  let o ← (Pipeline.toOutput {} m).toOption
  let bytes ← (Binary.moduleBytes o.payload).toOption
  guard (Bridge.moduleEq w expected && (Bridge.validateCore? o.payload).isSome &&
    (Bridge.encodeCore expected).toOption == some bytes)
  return bytes

/-- Ordinary WAX loses the demotion. Changing just the producer's ascription restores it. -/
private meta def downgrade : Option Bool := do
  let w := exampleModule true
  let ast ← (Convert.decompile w).toOption
  let text ← (Render.render ast).toOption
  guard (text == "type t_0 = fn() -> f32;\nfn f_0: t_0() -> f32 {\n    0x0p+0;\n    _ as f32;\n}\n")
  let ordinary ← checkSource text (exampleModule false)
  let marked ← checkSource (text.replace "0x0p+0" "(0x0p+0 : f64)") w
  return ordinary != marked && ordinary.size == 30 && marked.size == 35

#guard downgrade == some true

end Silmaril.Wasm.Wax.Full.Decompile.Param.F64Ascription.Tests
