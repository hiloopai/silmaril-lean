module

public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms

@[expose] public section

/-! # The decompiler's input stage and the Wax target bridge

For bytes `b` accepted by `Input.ofBytes` as `v`, **when `Bridge.toTarget v.module = .ok t`**,
the bridge (T7, `Wax.Full.Bridge`) returns that same target module from the bytes,
`decodeTarget b = .ok t`, and `t` projects back to `v.module` with the plain layout (no custom
sections, core framing). Neither decoding nor validation is repeated.

The `toTarget` success is a hypothesis, not a consequence: `toTarget` can fail with a `NonRep`
(`Bridge.inCoreModule` decides it in advance), and nothing here is stated for those modules or
for rejected bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Input

open Silmaril.Wasm

/-- The module of an accepted input is within the decoder's locals limit. -/
theorem ValidBytes.withinLocalsLimit {b : ByteArray} {v : ValidBytes b}
    (h : ofBytes b = .ok v) : Binary.Core.WithinLocalsLimit v.module :=
  Binary.Core.decode?_withinLocalsLimit (by unfold Binary.Core.decode?; rw [ofBytes_ok h])

/-- **Linkage to the bridge.** For accepted bytes, the bridge's byte entry returns the target
embedding of the accepted module, and that target projects back to it. -/
theorem decodeTarget_of_ofBytes {b : ByteArray} {v : ValidBytes b} (h : ofBytes b = .ok v)
    {t : Target.Module} (ht : Bridge.toTarget v.module = .ok t) :
    Bridge.decodeTarget b = .ok t ∧
      Bridge.toCoreModule t = .ok (v.module, Bridge.Layout.plain v.module) :=
  ⟨Bridge.decodeTarget_of_encodes v.encodes (ValidBytes.withinLocalsLimit h) ht,
    Bridge.toCoreModule_toTarget ht⟩

end Silmaril.Wasm.Wax.Full.Decompile.Input
