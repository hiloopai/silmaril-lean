module

public import Silmaril.Wasm.Wax.Compile.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.CoreFragment.Codec

/-! # Wax Core Fragment: binary codec laws (fragment only, not full Wax)

**Scope.** These laws are about the **Wax Core Fragment** of `docs/projects/wasm/wasm-wax.md` only:
its entry point `Silmaril.Wasm.Wax.toWasm` (fragment AST `Silmaril.Wasm.Wax.Module`, lowering
`Wax.lowerValid`, certified encoder `Binaryen.Exe.encodeModule?`). They say nothing about the
full Wax 0.3.0 development under `Silmaril.Wasm.Wax.Full`, whose writer and decoder bridge are in
`docs/projects/wasm/wasm-wax-full-bridge.md`.

**Core profile.** Every binary `toWasm` produces is of a lowered module `w` with
`lowerValid m = .ok w`, which is valid (`Validation.ModuleValid w`) and which the binary encodes
in the specification's grammar (`toWasm_profile`). Read-back additionally needs
`Binary.Core.WithinLocalsLimit w` (at most 50 000 locals per function, the decoder's only
restriction), and `toWasm_decode?` states exactly what happens without it.

* `toWasm_decode?`: decoding the output returns `w` exactly within the locals limit, and fails
  otherwise.
* `toWasm_canonical?`: the output is a fixed point of `Binary.Core.canonical?`.
* `toWasm_conforms_iff`: a binary `r` (such as the reference compiler's output with its `name`
  section) decodes like the output exactly when it encodes `w`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.CoreFragment.Codec

open Silmaril.Wasm Silmaril.Wasm.Wax Silmaril.Wasm.Binary.Core

/-- The fragment's validated lowering: it lowers with `lower` and the result is valid. -/
theorem lowerValid_ok {m : Wax.Module} {w : Wasm.Module} (h : lowerValid m = .ok w) :
    lower m = .ok w ∧ Validation.ModuleValid w :=
  Proofs.Wasm.Wax.CoreFragment.Codec.lowerValid_ok h

/-- **Core profile of the output**: a valid lowered module that the bytes encode. -/
theorem toWasm_profile {m : Wax.Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w, lowerValid m = .ok w ∧ Validation.ModuleValid w ∧ Encodes b.data.toList w :=
  Proofs.Wasm.Wax.CoreFragment.Codec.toWasm_profile h

/-- The output is the certified encoder's bytes of the validated lowering. -/
theorem toWasm_encodes {m : Wax.Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w bs, lowerValid m = .ok w ∧ Binaryen.Exe.encodeModule? w = .ok bs ∧ b = ⟨bs.toArray⟩ :=
  Proofs.Wasm.Wax.CoreFragment.Codec.toWasm_encodes h

/-- **Read-back.** -/
theorem toWasm_decode? {m : Wax.Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lowerValid m = .ok w) : (decode? b = some w ↔ WithinLocalsLimit w) ∧
      (decode? b = none ↔ ¬ WithinLocalsLimit w) :=
  Proofs.Wasm.Wax.CoreFragment.Codec.toWasm_decode? h hw

/-- **Canonicity.** -/
theorem toWasm_canonical? {m : Wax.Module} {b : ByteArray} {w : Wasm.Module}
    (h : toWasm m = .ok b) (hw : lowerValid m = .ok w) (hmax : WithinLocalsLimit w) :
    canonical? b = some b.data.toList :=
  Proofs.Wasm.Wax.CoreFragment.Codec.toWasm_canonical? h hw hmax

/-- **Conformance by decoding.** -/
theorem toWasm_conforms_iff {m : Wax.Module} {b : ByteArray} {w : Wasm.Module}
    (h : toWasm m = .ok b) (hw : lowerValid m = .ok w) (hmax : WithinLocalsLimit w)
    (r : ByteArray) : decode? r = decode? b ↔ Encodes r.data.toList w :=
  Proofs.Wasm.Wax.CoreFragment.Codec.toWasm_conforms_iff h hw hmax r

end Silmaril.Wasm.Wax.CoreFragment.Codec
