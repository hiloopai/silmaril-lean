module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.ProducerDetached.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.ProducerDetached.Thms

/-! # A hinted source, through the production resolver

`src` has `#[unlikely]` on an `if`. Through the production parser, lowering and
`Resolve.module_`, the branch hint lands in the output's code metadata while the payload
body is hint-free, as `resolve_payload_detached` states for every resolved payload, and the
payload validates. -/

namespace Silmaril.Wasm.Wax.Full.Validate.ProducerDetachedTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def src : String := "fn f(c: i32) -> i32 { #[unlikely] if c { return 1; } 0; }"

def resolved : Except String Output := do
  let m ← (parseString src).mapError fun _ => "parse error"
  let t ← Lower.lowerModule m
  Resolve.module_ {} t

/-- The hint is in the metadata, every payload body is hint-free, and the payload
validates. -/
def summary : Except String (Bool × Bool × Bool) := do
  let o ← resolved
  pure (!o.metadata.code.isEmpty,
    o.payload.code.all fun c => (preorderList c.body).all fun j => !isHintedNode j,
    checkModule o.payload true matches .ok)

meta section

#guard summary == .ok (true, true, true)

end

end Silmaril.Wasm.Wax.Full.Validate.ProducerDetachedTests
