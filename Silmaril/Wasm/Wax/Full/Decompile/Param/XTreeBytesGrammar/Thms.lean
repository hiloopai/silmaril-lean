module

public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytes.Thms

@[expose] public section

/-! # XTrees modules from any bytes in the binary grammar

Instances of `BytesGrammar` for every `xtreesModL fs` that `decompile_xtreesModL` covers.
Production `decompileBytes` returns `xtreesAstL fs`:
* on any bytes the binary grammar relates to `xtreesModL fs`, under the symbolic decoder cap
  `Decode.maxLocals`;
* on any bytes the certified decoder reads to `xtreesModL fs`. The decoder checks the cap
  itself, so this form needs no `hlim`.

There are no encoder bounds here: the bytes need not be the encoder's output.

**Scope.** Decompilation of grammar-valid input bytes. This is not render/parse for general
XTrees, not recompilation, and not Wasm semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **XTrees, any grammar-valid bytes.** -/
theorem xtreesModL_decompileBytes_of_encodes (fs : List (String × XFnL))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs)
    (htys : xtypesOkL fs = true)
    (hlim : ∀ p ∈ fs, p.2.locals.length ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    {b : ByteArray} (he : Silmaril.Wasm.Binary.Core.Encodes b.data.toList (xtreesModL fs)) :
    Convert.decompileBytes b = .ok (xtreesAstL fs) :=
  decompileBytes_of_encodes_decompile (decompile_xtreesModL fs hlen hnd hb htys)
    (xtreesModL_withinLocalsLimit fs hlim) he

/-- **XTrees, any bytes the decoder reads to the module.** -/
theorem xtreesModL_decompileBytes_of_decode (fs : List (String × XFnL))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs)
    (htys : xtypesOkL fs = true) {b : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (xtreesModL fs)) :
    Convert.decompileBytes b = .ok (xtreesAstL fs) :=
  decompileBytes_of_decode_decompile hd (decompile_xtreesModL fs hlen hnd hb htys)

end Silmaril.Wasm.Wax.Full.Decompile.Param
