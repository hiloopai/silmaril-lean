module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesCanon

/-! # Byte canonicalization of `KTree` modules through production compile-back

These are compositions of `KTreesEncode` (#9241) with the existing byte normal form
`Binary.Core.canonical?`, which decodes and then re-encodes. They separate two kinds of equation.

**The bind-to-encode equation** (`bytesFixpoint_ktreesMod`). This is the statement
`(RoundTrip.compileCore p >>= encodeModule?) = .ok bs` for the encoder's own bytes `bs`. Here `p`
is production's parse of the rendered decompilation of `bs`, so the composite pipeline on `bs`
returns `bs` itself. Earlier, `bytesRoundTrip_ktreesMod` gave only the shared module; this states
the equation.

**Canonicalization, not raw equality** (`bytesCanon_ktreesMod`). Let `b` be any bytes the
production decoder accepts as `ktreesMod fs`. Then production `decompileBytes b` is
`ktreesAst fs`. The rest of the pipeline gives the encoder's bytes `bs`, which is exactly
`canonical? b`. So the pipeline computes the existing normal form of its input. Its output equals
the raw input only when `b` is canonical. The padded sample shows that the input need not be:
* `ktreesSamplePaddedBytes` is the sample's encoder bytes plus a custom section, so it differs
  from them (`ktreesSamplePadded_ne`);
* the decoder accepts it as the sample module (`ktreesSamplePadded_decodeModule`);
* its normal form is `ktreesSampleBytes` (`ktreesSamplePadded_canonical`);
* the production pipeline turns it into `ktreesSampleBytes`, not into itself
  (`ktreesSamplePadded_pipeline`).

Each sample fact is kernel-checked. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-- **The bind-to-encode fixed point** of the encoder's own bytes. -/
theorem bytesFixpoint_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs txt p, encodeModule? (ktreesMod fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) ∧
      Render.render (ktreesAst fs) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon.bytesFixpoint fs hlen hnd hcalls hd hexport
    hcode

/-- **Canonicalization** of every accepted encoding: the pipeline's bytes are `canonical? b`. -/
theorem bytesCanon_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs txt p, encodeModule? (ktreesMod fs) = .ok bs ∧
      Render.render (ktreesAst fs) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs ∧
      ∀ b : ByteArray, Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) →
        Convert.decompileBytes b = .ok (ktreesAst fs) ∧ Binary.Core.canonical? b = some bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon.bytesCanon fs hlen hnd hcalls hd hexport hcode

/-! ## A non-canonical accepted encoding -/

theorem ktreesSamplePadded_ne : ktreesSamplePaddedBytes ≠ ktreesSampleBytes :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon.padded_ne

theorem ktreesSamplePadded_decodeModule :
    Binary.Core.Decode.decodeModule ⟨ktreesSamplePaddedBytes.toArray⟩ =
      .ok (ktreesMod ktreesSample) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon.padded_decodeModule

theorem ktreesSamplePadded_canonical :
    Binary.Core.canonical? ⟨ktreesSamplePaddedBytes.toArray⟩ = some ktreesSampleBytes :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon.padded_canonical

/-- The production pipeline turns the padded bytes into the encoder's bytes. -/
theorem ktreesSamplePadded_pipeline :
    ∃ txt p, Convert.decompileBytes ⟨ktreesSamplePaddedBytes.toArray⟩ =
        .ok (ktreesAst ktreesSample) ∧
      Render.render (ktreesAst ktreesSample) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok ktreesSampleBytes :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon.padded_pipeline

end Silmaril.Wasm.Wax.Full.Decompile.Param
