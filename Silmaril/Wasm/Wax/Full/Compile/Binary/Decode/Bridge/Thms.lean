module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Bridge

public section

/-! # The Wax reader and the decompiler's byte entry agree on checked bytes

Bytes reach Wax by two readers:

* the decompiler's entry, `Bridge.decodeTarget`. It runs the certified Core decoder
  (`Binary.Core.decode?`, i.e. `Binary.Core.Decode.decodeModule`, which the decompiler's
  input stage also uses) and embeds the Core module (`toTarget`). Custom sections are
  not part of a Core module, so names, hints, priorities and target features are dropped;
* this track's Wax reader, `decodeModule`. It reads the full target shape, custom
  sections included.

On the bytes of `Bridge.encodeChecked o`, the two agree. Under the writer bounds of
`decodeModule_outputBytes_code`:

* the Wax reader returns exactly `o.payload`, with no type-name erasure left over;
* the payload's Core projection is the module `m` that the checked encoder fixed. With core
  framing, `m` is also what the Core decoder returns, and `decodeTarget` returns exactly
  `toTarget m`;
* the Wax reader also recovers what the Core path drops: `Norm.metadata o` and
  `Norm.encoding`, with no flags.

**The missing condition, and why it holds here.** `decodeModule_outputBytes_code` returns
the payload with type names erased (`Norm.recType`). On checked bytes the erasure is the
identity: `Bridge.toCoreModule` rejects every type-name annotation (`unannotated`), and
`encodeChecked` succeeds only if `toCoreModule` does (`types_norm_of_toCoreModule`).

**Scope.** This is a composition of the reader and the bridge, not decompiler
reconstruction. Bytes the Wax writer did not produce are outside it, and so is the
`name` section and other metadata that the decompiler would reconstruct.
With compact-import framing the Core decoder does not apply (`encodeChecked_compact` gives
the extension grammar instead). The Wax-reader part still holds there. -/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Silmaril.Wasm.Wax.Full.Bridge

/-- A payload in the bridge's Core domain has no type names: `Norm.recType` leaves its types
unchanged. -/
theorem types_norm_of_toCoreModule {t : Target.Module} {ml : Wasm.Module × Layout}
    (h : toCoreModule t = .ok ml) : t.types.map Norm.recType = t.types :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Bridge.types_norm_of_toCoreModule h

/-- **The Wax reader on checked bytes.** On the bytes of `encodeChecked o`, under the
writer bounds, the Wax reader returns exactly the payload, the normal-form metadata and
encoding, and no flags. The payload's Core projection is the checked module `m`. With core
framing, the Core decoder used by the decompiler returns `m`, and `decodeTarget` returns
exactly `toTarget m`. -/
theorem decodeModule_encodeChecked (o : Target.Output) (hf : Fits.module o.payload)
    (hmd : (o.metadata.code.map (·.1)).Nodup)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup)
    (hhint : ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints, Fits.hints x.2)
    (hpri : ∀ e ∈ o.metadata.code, ∀ p, e.2.priority = some p →
      p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32)
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (h : encodeChecked o = .ok b) :
    ∃ d m l, decodeModule b = .ok d ∧ toCoreModule o.payload = .ok (m, l) ∧
      d.output.payload = o.payload ∧ toCoreModule d.output.payload = .ok (m, l) ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] ∧
      (framing o.encoding = .core →
        Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok m ∧
        ∀ t', decodeTarget b = .ok t' ↔ toTarget m = .ok t') :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Bridge.decodeModule_encodeChecked o hf hmd hord
    hhint hpri hpos hcov h

end Silmaril.Wasm.Wax.Full.Binary.Decode
