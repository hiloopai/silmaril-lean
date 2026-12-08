module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallCycle

/-! # The `LCall` family from source text to bytes and back to WAX

**`decompileBytes_render_lcAst`.** For the direct-call family (`LCFn`: declared locals, writes,
direct calls), production `Render.render (lcAst fs)` gives `s`. Production `parseBytes` reads its
UTF-8 as `p` with `SameUpToLoc p (lcAst fs)`. The production pipeline returns
`Pipeline.toOutput {} p = .ok (lcOutput fs)`, and the production writer returns bytes `b` with
`Core.Decode.decodeModule b = .ok (lcMod fs)`. Production `Convert.decompileBytes b` returns
exactly `lcAst fs`.

**Composition, public headers only; no body, resolver or decompiler proof is repeated.**
* Source to decoded module: `decode_render_lcAst` (`LCallBytes`).
* Source side up to locations: `CExprLCall.parseBytes_render_lcAst_same`. Both give the same `s`
  and `p` because `.ok` is injective.
* Decoded module to WAX: the generic `Decompile.decompileBytes_of_decode_decompile`
  (`BytesGrammar`) at `decompile_lcMod` (`LCallDecompile`), with `lcCallsOk fs` from
  `LCTyped fs` (`lcTyped_iff`).

**Equality.** The decompiler side is an exact equality: `decompileBytes` returns `lcAst fs`. It is
stated only on the bytes this chain writes for the family; it is not a general decompile theorem.
The source side holds up to locations. No export-order or other normalization is involved.

**Premises**, exactly those of `decode_render_lcAst`, all explicit:
* typing `LCTyped fs` and distinct export names;
* `hd : lcDepth fs + 3 ≤ Elab.dispatchFuel`, inherited verbatim. It is production's internal
  `Elab`/`Lower` dispatch cap, not caller fuel. This is a conditional intermediate, not the
  no-fuel endpoint: `hd` can be removed only after **both** uncapped production entry points
  (`Elab` and `Lower`) are on `main` **and** the forward theorem `LCallBody.lowerModule_lcAst`
  (with `LCallPipeline`/`LCallBytes` above it) is restated without it;
* the `u32` format sizes `hlen`, `hfun`, `hexp`, `hcode`, `hname`;
* the decoder's implementation limit `hnl` (declared locals at most `Core.Decode.maxLocals`), kept
  separate from the format sizes.

**Not claimed.** A general decompile theorem; name resolution beyond the round-trip spellings;
grammar coverage beyond the family.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-- **Source text, bytes, and back to WAX** for the `LCall` family. -/
theorem decompileBytes_render_lcAst (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32) :
    ∃ s p b, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      SameUpToLoc p (lcAst fs) ∧ Pipeline.toOutput {} p = .ok (lcOutput fs) ∧
      Binary.outputBytes (lcOutput fs) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) ∧
      Convert.decompileBytes b = .ok (lcAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallCycle.cycle fs ht hnd hd hlen hnl hfun hexp hcode
    hname

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle
