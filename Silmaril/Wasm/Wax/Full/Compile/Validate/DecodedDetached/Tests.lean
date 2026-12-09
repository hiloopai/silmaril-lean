module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.DecodedDetached.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.DecodedDetached.Thms

/-! # A hinted binary, through the production decoder

`src` has `#[unlikely]` on an `if`. It is compiled to bytes through the production
parser, lowering, resolver and `Binary.outputBytes`, so the binary carries a
`metadata.code.branch_hint` section. `Binary.Decode.decodeModule` reads it back: the hint
is in the decoded code metadata, every payload body is hint-free, as
`decodeModule_payload_detached` states for every decoded payload, and the payload
validates. -/

namespace Silmaril.Wasm.Wax.Full.Validate.DecodedDetachedTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def src : String := "fn f(c: i32) -> i32 { #[unlikely] if c { return 1; } 0; }"

def bytes : Except String ByteArray := do
  let m ← (parseString src).mapError fun _ => "parse error"
  let t ← Lower.lowerModule m
  let o ← Resolve.module_ {} t
  Binary.outputBytes o

/-- The hint is in the decoded metadata, every payload body is hint-free, and the payload
validates. -/
def summary : Except String (Bool × Bool × Bool) := do
  let b ← bytes
  let d ← (Binary.Decode.decodeModule b).mapError fun _ => "decode error"
  pure (!d.output.metadata.code.isEmpty,
    d.output.payload.code.all fun c => (preorderList c.body).all fun j => !isHintedNode j,
    checkModule d.output.payload true matches .ok)

meta section

#guard summary == .ok (true, true, true)

end

end Silmaril.Wasm.Wax.Full.Validate.DecodedDetachedTests
