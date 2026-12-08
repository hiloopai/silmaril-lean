module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipeline.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallBytes

/-! # The `LCall` family through the production writer and the Core decoder

**`resolve_decode_lcFns`.** Production resolution of `multiLowered (lcFns fs)` returns exactly
`lcOutput fs`. The production writer `Binary.outputBytes` on that output, `name` section included,
returns bytes `b`, and the certified Core decoder reads `b` back as exactly `lcMod fs`.

**`decode_render_lcAst`**, the WAX input corollary. Production `Render.render (lcAst fs)` succeeds,
and production `parseBytes` parses the rendered WAX text's UTF-8 to a module `p`.
`Pipeline.toOutput {} p` returns `lcOutput fs` (`LCallPipeline`'s
`toOutput_parseBytes_render_lcAst`). The production writer emits Wasm bytes for that output, and
the Core decoder decodes them into the Core module `lcMod fs`.

**Composition, no new body or resolver lemmas.**
* The writer and decoder are `MultiFnWriter`'s `multiOutput_decode`. Its body premises come from:
  * `resolvesBodyC_toM` and `toCore_lcBcode` (`LCallResolve`);
  * `frag_lcBcode` (`LCallFrag`);
  * `Frag.hintFree` and `Frag.dataIdxs` (`CoreGrammar`).
* `multiPayload_lcFns` identifies the payload with `lcPayload fs`.
* The resolved-body choice is made inside the proof and agrees with `lcBcode` by
  `ResolvesBodyC.unique`. Neither it nor a Core-code function appears in a statement.

**Premises of `resolve_decode_lcFns`.**
* **Calls:** every call targets an existing function (`hc`, `callsBelow fs.length`).
* **Format limits (`u32`):**
  * fewer than `2 ^ 32` functions (`hlen`);
  * the function, export and code section contents of `lcPayload fs` (`hfun`, `hexp`,
    `hcode`) and the `name` content (`hname`) within `u32` sizes.

  These are stated on the explicit payload and names, not discharged by fixed numbers.
  The code bound is stated for the bytes the writer emits.
* **Decoder limit, kept separate:** every function declares at most
  `Core.Decode.maxLocals` locals (`hnl`). This is the certified decoder's implementation limit,
  not a format limit. `LCFn.bounded` (`2 + nl < 2 ^ 32`) does not imply it.

**Premises of `decode_render_lcAst`**: the format and decoder premises above, plus those
inherited from `toOutput_parseBytes_render_lcAst`, forwarded verbatim:
* `ht : LCTyped fs`, from which `hc` follows by `LCTyped.callsBelow`;
* `hnd`, distinct export names;
* **`hd : lcDepth fs + 3 ≤ Elab.dispatchFuel`**, `LCallBody`'s structural depth condition against
  production's fixed internal `Elab`/`Lower` dispatch caps. It is inherited, not new, and it is
  not caller fuel.

No other fuel or validator-success premise is added.

**Not claimed.**
* Validation of the decoded module beyond what `toOutput` (which runs Wax's validator) already
  states.
* Any relation between `b` and `Binary.moduleBytes` of the payload.
* WAT, decompilation, or a converse for untyped `fs`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-- **Resolution, then the writer, then the decoder**, for the `LCall` family. -/
theorem resolve_decode_lcFns {fs : List (String × LCFn)}
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32) :
    Resolve.module_ {} (multiLowered (lcFns fs)) = .ok (lcOutput fs) ∧
      ∃ b, Binary.outputBytes (lcOutput fs) = .ok b ∧
        Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallBytesP.resolve_decode hc hlen hnl hfun hexp hcode
    hname

/-- **From WAX input to a decoded Core module.** The rendered WAX text of `lcAst fs`, parsed
from its UTF-8 by production `parseBytes`, compiles to `lcOutput fs`. The production writer emits
Wasm bytes for it, and the Core decoder decodes those bytes into the Core module `lcMod fs`. `ht`, `hnd` and `hd` are inherited verbatim from `toOutput_parseBytes_render_lcAst`.
`hd` is `LCallBody`'s depth condition against production's fixed dispatch caps, not caller
fuel. -/
theorem decode_render_lcAst (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32) :
    ∃ s p b, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) ∧ Binary.outputBytes (lcOutput fs) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallBytesP.decode_render fs ht hnd hd hlen hnl hfun hexp
    hcode hname

end Silmaril.Wasm.Wax.Full.Decompile.Param
