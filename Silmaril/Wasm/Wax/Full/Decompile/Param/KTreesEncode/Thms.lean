module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Binary.Core.Decode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesEncode

/-! # `ktreesMod fs` in bytes: encoder success, read-back, decompile and compile-back

**Encoder success** (`ktreesMod_encodeModule_ok`). Production `encodeModule?` succeeds on
`ktreesMod fs` under two explicit size guards: the export-section bound `kModExportBound fs` and
the code-section bound `kModCodeBound fs`, both below `2 ^ 32`. Every other `u32` guard follows
from them: the vector counts, every name, every code entry's size prefix, and the
function-section frame. The type section is a fixed pair of types. Tree code reuses the `XTree`
expression bound read-only through `KTree.toX`. No tree is restricted.

**Two kinds of bytes.** These are kept apart.
* **The encoder's own bytes** `bs`, where `encodeModule? (ktreesMod fs) = .ok bs`:
  * the core decoder reads them back exactly (`decode_ktreesMod_of_encoded`);
  * production `decompileBytes` gives `ktreesAst fs` (`decompileBytes_ktreesMod_of_encoded`).
* **Any bytes `b` the production decoder accepts as `ktreesMod fs`** (`decodeModule b = .ok
  (ktreesMod fs)`), whatever their LEB128 widths, custom sections or omitted empty sections:
  `decompileBytes b` gives `ktreesAst fs` too (`decompileBytes_ktreesMod_of_decode`). Such
  bytes need not equal the encoder's. Recompiling yields the module, and re-encoding gives the
  canonical `bs`, not `b`.

**Byte compile-back** (`bytesRoundTrip_ktreesMod`). The encoder's bytes `bs` round-trip through
production code: decompile `bs`, render, parse, then `RoundTrip.compileCore`. The result is
`ktreesMod fs` again, whose encoding is `bs`. The premises are:
* the index bound;
* distinct names;
* `callsOk`;
* the depth bound of `pipeline_ktreesMod_of_depth`;
* the two size guards.

**Kernel-checked sample** (`ktreesSample`). It has mixed widths, a forward call, a self-call, a
rotation, and negative and positive literals. Every premise is discharged by `decide +kernel`,
and the encoder writes exactly `ktreesSampleBytes`. Those bytes go through decompile, render,
parse and `compileCore`, and re-encode to the same bytes (`ktreesSample_bytesFixpoint`).

**Not covered.** Bytes produced by `Pipeline.compile` or other output paths, and Wasm semantics.
Validation is `KTrees.ktreesMod_valid`. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

/-- **Encoder success** under the two size guards. -/
theorem ktreesMod_encodeModule_ok (fs : List (String × KFn))
    (hexport : kModExportBound fs < 2 ^ 32) (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (ktreesMod fs) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.encodeModule_ok fs hexport hcode

/-- The module declares no locals. -/
theorem ktreesMod_withinLocalsLimit (fs : List (String × KFn)) :
    Binary.Core.WithinLocalsLimit (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.withinLocalsLimit fs

/-- **The encoder's own bytes read back** as the module. -/
theorem decode_ktreesMod_of_encoded (fs : List (String × KFn)) {bs : List UInt8}
    (henc : encodeModule? (ktreesMod fs) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = some (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.decode_of_encoded fs henc

/-- **The encoder's own bytes decompile** to `ktreesAst fs`. -/
theorem decompileBytes_ktreesMod_of_encoded (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    {bs : List UInt8} (henc : encodeModule? (ktreesMod fs) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.decompileBytes_of_encoded fs hlen hnd hcalls
    henc

/-- **Any bytes the decoder accepts as the module** decompile to `ktreesAst fs`. -/
theorem decompileBytes_ktreesMod_of_decode (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    {b : ByteArray} (hb : Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    Convert.decompileBytes b = .ok (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.decompileBytes_of_decode fs hlen hnd hcalls hb

/-- **Byte compile-back** of the encoder's own bytes. -/
theorem bytesRoundTrip_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs txt p, encodeModule? (ktreesMod fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) ∧
      Render.render (ktreesAst fs) = .ok txt ∧ parseString txt = .ok p ∧
      RoundTrip.compileCore p = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.bytesRoundTrip fs hlen hnd hcalls hd hexport
    hcode

/-! ## The kernel-checked sample -/

/-- The encoder writes exactly `ktreesSampleBytes`. -/
theorem ktreesSample_encodeModule :
    encodeModule? (ktreesMod ktreesSample) = .ok ktreesSampleBytes :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.sample_encodeModule

/-- They read back as the module. -/
theorem ktreesSample_decode :
    Binary.Core.decode? ⟨ktreesSampleBytes.toArray⟩ = some (ktreesMod ktreesSample) :=
  decode_ktreesMod_of_encoded _ ktreesSample_encodeModule

/-- They decompile to the sample's AST. -/
theorem ktreesSample_decompileBytes :
    Convert.decompileBytes ⟨ktreesSampleBytes.toArray⟩ = .ok (ktreesAst ktreesSample) :=
  decompileBytes_ktreesMod_of_encoded _
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.sample_len
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.sample_nodup
    Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.sample_callsOk ktreesSample_encodeModule

/-- **Production byte compile-back of the sample**: its bytes go through decompile, render,
parse and `compileCore`, and re-encode to exactly the same bytes. -/
theorem ktreesSample_bytesFixpoint :
    ∃ txt p, Convert.decompileBytes ⟨ktreesSampleBytes.toArray⟩ =
        .ok (ktreesAst ktreesSample) ∧
      Render.render (ktreesAst ktreesSample) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok ktreesSampleBytes :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesEncode.sample_bytesFixpoint

end Silmaril.Wasm.Wax.Full.Decompile.Param
