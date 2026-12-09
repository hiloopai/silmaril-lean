module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleLocals.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeBytes

@[expose] public section

/-! # XTrees modules from their encoder bytes

For every `xtreesModL fs` covered by `decompile_xtreesModL`, the production encoder writes bytes
`bs`, and production `Convert.decompileBytes` reads `bs` back to the decompiled AST
`xtreesAstL fs`. That covers all 16 `XTree` node kinds, several functions, mixed numeric locals
and calls. The hypotheses come in three groups:

* **Decompile:** distinct export names, parameters plus locals below `2 ^ 32`, and well-typed
  bodies (`xtypesOkL`). The function count comes from `htype`.
* **Encoder:** the three section bounds `xModTypeBound`, `xModExportBound` and `xModCodeBound`,
  each below `2 ^ 32` (#8902). The opcode guard comes from typing, and the locals premise from
  the code bound (`XTreeModuleLocals`, via #8901).
* **Decoder:** the production decoder's documented resource check, at most `Decode.maxLocals`
  declared locals per function. This is the only condition the decoder adds:
  `decode?_complete` needs only the binary grammar and this limit. It is stated symbolically.

The proof reuses the generic bridge `decompileBytes_of_encoded_decompile` (#8878).

**Scope.** Bytes the production encoder writes, decompiled to an AST. This covers no arbitrary
input bytes, no source render/parse for general XTrees, and no recompilation or semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Within the decoder's locals limit. -/
theorem xtreesModL_withinLocalsLimit (fs : List (String × XFnL))
    (hlim : ∀ p ∈ fs, p.2.locals.length ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (xtreesModL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeBytes.withinLocalsLimit fs hlim

/-- **XTrees, encoder bytes to `decompileBytes`.** -/
theorem xtreesModL_encode_decompileBytes (fs : List (String × XFnL))
    (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs) (htys : xtypesOkL fs = true)
    (htype : xModTypeBound fs < 2 ^ 32) (hexport : xModExportBound fs < 2 ^ 32)
    (hcode : xModCodeBound fs < 2 ^ 32)
    (hlim : ∀ p ∈ fs, p.2.locals.length ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (xtreesModL fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.XTreeBytes.encode_decompileBytes fs hnd hb htys htype
    hexport hcode hlim

end Silmaril.Wasm.Wax.Full.Decompile.Param
