module

public import Silmaril.Wasm.Binary.Core.Canonical.Defs

@[expose] public section

/-! # Byte-level lifting of module-level round trips

A module-level round trip (for example Wasm → Wax → Wasm, as in
`Wax.Full.Decompile.RoundTrip.pipeline`) is a function `P : Wasm.Module → Except ε Wasm.Module`.
`liftBytes P b` runs it on binaries: decode `b` with the complete decoder, run `P`, and write the
result with the certified encoder `Binaryen.Exe.encodeModule?`. The laws are in
`RoundTrip/Thms.lean`; the module-level facts they need (`P w = .ok w`, or `.ok w'` for a stated
normalization `w'`) are the round-trip pipeline's own obligations.
-/

namespace Silmaril.Wasm.Binary.Core

/-- Run a module-level round trip on a binary: decode, `P`, encode canonically. -/
def liftBytes {ε : Type} (P : Wasm.Module → Except ε Wasm.Module) (b : ByteArray) :
    Option (List UInt8) := do
  let w ← decode? b
  let w' ← (P w).toOption
  (Binaryen.Exe.encodeModule? w').toOption

end Silmaril.Wasm.Binary.Core
