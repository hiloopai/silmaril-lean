module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBytesWat

/-! # KTree Wasm bytes → Wax → `.plain` WAT → Core

These theorems compose results already on main:
* `decompileBytes_ktreesMod_of_decode` and `decompileBytes_ktreesMod_of_encoded` (#9241);
* `bytesCanon_ktreesMod` (#9246);
* the WAT round trip `decompile_compileWat_readback_ktrees` (#9292).

They keep three statements apart:
* **Accepted bytes → the decoded Core module** (`bytes_wat_core_ktrees`). Let `b` be any bytes
  that production `decodeModule` reads as `ktreesMod fs`. Then:
  * `decompileBytes b` is `ktreesAst fs`;
  * Wax renders it, and production `compileWat` returns `ktreesWatText fs`;
  * `CoreWat.textCore` reads that text back as `ktreesMod fs`, the module `b` decoded to.

  This is an equation of Core modules; it says nothing about bytes.
* **Encoder bytes → raw equality** (`encoded_wat_core_ktrees`). The encoder's own bytes `bs`
  take the same path, and re-encoding the WAT read-back gives exactly `bs`.
* **Accepted bytes → canonical re-encoding** (`bytes_wat_canonical_ktrees`). For any accepted
  `b`, re-encoding the WAT read-back gives `canonical? b`. That is `b` itself only when `b` is
  canonical.

The padded sample shows the difference (`ktreesSamplePadded_wat`). `ktreesSamplePaddedBytes`
carries an extra custom section, so it differs from the encoder's bytes, yet the decoder accepts
it as the sample module. It goes through Wax and WAT back to the sample module, and re-encodes to
`ktreesSampleBytes`, not to itself. Every sample fact is kernel-checked.

**Premises**, all explicit:
* decoding: `decodeModule b = .ok (ktreesMod fs)`;
* module size: `fs.length < 2 ^ 32`;
* distinct export names, which the decompiler needs;
* calls: `callsOk fs`;
* production fuel: every tree's elaboration depth at most `99998`;
* export names: each under `2 ^ 32` UTF-8 bytes (the WAT lexer's bound);
* encoder size guards: `kModExportBound` and `kModCodeBound`, needed only where bytes are
  produced.

Beyond these, export names may be any strings. There is no validation claim here; see
`ktreesMod_valid`. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-- **Accepted bytes → Wax → WAT → the decoded Core module.** -/
theorem bytes_wat_core_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    {b : ByteArray} (hdec : Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    Convert.decompileBytes b = .ok (ktreesAst fs) ∧
      ∃ s, Render.render (ktreesAst fs) = .ok s ∧
        Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs) ∧
        CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.bytes_wat_core fs hlen hnd hcalls hd hn
    hdec

/-- **Encoder bytes → Wax → WAT → Core → the same bytes.** -/
theorem encoded_wat_core_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hexport : kModExportBound fs < 2 ^ 32) (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (ktreesMod fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) ∧
      (∃ s, Render.render (ktreesAst fs) = .ok s ∧
        Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs)) ∧
      (CoreWat.textCore (ktreesWatText fs)).map encodeModule? = some (.ok bs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.encoded_wat_core fs hlen hnd hcalls hd hn
    hexport hcode

/-- **Accepted bytes → … → `canonical? b`**: the WAT read-back re-encodes to the normal form
of the input, not to the input. -/
theorem bytes_wat_canonical_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hexport : kModExportBound fs < 2 ^ 32) (hcode : kModCodeBound fs < 2 ^ 32)
    {b : ByteArray} (hdec : Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    ∃ bs, Binary.Core.canonical? b = some bs ∧
      (CoreWat.textCore (ktreesWatText fs)).map encodeModule? = some (.ok bs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.bytes_wat_canonical fs hlen hnd hcalls hd
    hn hexport hcode hdec

/-- **The padded sample**: non-canonical accepted bytes go through Wax and WAT back to the
sample module, and re-encode to `ktreesSampleBytes`, which differ from the input. -/
theorem ktreesSamplePadded_wat :
    Convert.decompileBytes ⟨ktreesSamplePaddedBytes.toArray⟩ = .ok (ktreesAst ktreesSample) ∧
      (∃ s, Render.render (ktreesAst ktreesSample) = .ok s ∧
        Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText ktreesSample)) ∧
      CoreWat.textCore (ktreesWatText ktreesSample) = some (ktreesMod ktreesSample) ∧
      (CoreWat.textCore (ktreesWatText ktreesSample)).map encodeModule? =
        some (.ok ktreesSampleBytes) ∧
      ktreesSamplePaddedBytes ≠ ktreesSampleBytes :=
  have ⟨h1, h2, h3, h4⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.padded_wat
  ⟨h1, h2, h3, h4, ktreesSamplePadded_ne⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
