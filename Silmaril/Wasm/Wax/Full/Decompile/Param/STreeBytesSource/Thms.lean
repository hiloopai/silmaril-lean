module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Defs
import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxCoreTotal.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Thms

/-! # Wasm bytes to canonical WAX source and back to Core for every `STree`

The text and decompiled AST depend only on the decoded Core module, not on the byte spelling.
The parsed AST agrees after erasing locations. The writer instance includes the custom `name`
section; only this instance needs a size bound. No equality of re-encoded bytes is claimed. -/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource

open Silmaril.Wasm.Wax.Full
open OneFuncWriter STreeWriter

/-- Every accepted encoding yields the same canonical AST, text and exact Core module. -/
theorem readback_of_decode {e : STree} {b : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (treeMod .i32 (stCode e))) :
    Readback e b := by
  obtain ⟨p, hr, hp, hl⟩ := parseString_render_stModule e
  obtain ⟨q, hq, hc⟩ := compileCore_stModule e
  exact ⟨hd, decompileBytes_of_decode_decompile hd (decompile_stTree_bound e), hr,
    p, hp, hl, Except.ok.inj (hq.symm.trans hp) ▸ hc⟩

/-- Grammar membership suffices: the sole function declares no locals. -/
theorem readback_of_encodes {e : STree} {b : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes b.data.toList (treeMod .i32 (stCode e))) :
    Readback e b :=
  readback_of_decode (Silmaril.Wasm.Binary.Core.Decode.decodeModule_complete he (by simp [treeMod]))

/-- The production writer succeeds under its `u32` code-section size bound, and its precise
output goes through the full source read-back. -/
theorem stOut_readback {e : STree} (hsz : stLen e + 8 < 2 ^ 32) :
    let b : ByteArray := ⟨(frameBytes (stBodyBytes e)).toArray⟩
    Binary.outputBytes (stOut e) = .ok b ∧ Readback e b := by
  obtain ⟨hw, _, hd, _⟩ := stOut_writer hsz
  exact ⟨hw, readback_of_decode hd⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource
