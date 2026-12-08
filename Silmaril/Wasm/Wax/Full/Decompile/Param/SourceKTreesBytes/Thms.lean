module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSourceKTreesBytes

/-! # The `KTree` family from source text to decoded bytes

**`decode_parseBytes_ktreesText`.** Production `parseBytes` reads the family's source text
`ktreesText fs` as `p`. The production pipeline returns `Pipeline.toOutput {} p = .ok o`, the
production writer returns `Binary.outputBytes o = .ok b`, and the certified Core decoder returns
`Core.Decode.decodeModule b = .ok (ktreesMod fs)`, the family's expected Wasm module.
`decode_render_ktreesAst` is the same from `Render.render (ktreesAst fs)`. `resolve_decode` is the
resolver-to-decoder step alone.

**`decompileBytes_parseBytes_ktreesText`** closes the cycle on the same premises. The parsed `p`
is `SameUpToLoc p (ktreesAst fs)` (`KTreesParse.parseBytes_ktreesText`), and production
`Convert.decompileBytes b` on the written bytes returns exactly `ktreesAst fs`
(`KTreesEncode.decompileBytes_ktreesMod_of_decode`, #9241). The decompiler side is an exact
equality; the source side holds up to locations. No export-order or other normalization is
involved: the family exports in field order. The decoded module's validity is
`ktreesMod_valid` (`KTrees.Thms`), not restated here.

**Composition, no new body lemmas.**
* The source half is `SourceKTrees.toOutput_parseBytes_ktreesText` (#9937).
* Resolution is `resolve_ktreesLowered_bcode` (#9973) at `ktreesLowered_eq_multi`. Because
  `.ok` is injective, the pipeline's `o` is the resolver's output.
* The writer and decoder are `multiOutput_decode` (#9970). Its body premises come from
  `KTree.resolvesBodyC_bcode`, `KTree.toCore_bcode` (#9973), `KTree.frag_bcode` (#9981),
  `Frag.hintFree` and `Frag.dataIdxs` (#9976), with `callsBelow_of_callsOk`.
* The resolved-body function `R` is chosen inside the proof. Its agreement with `KTree.bcode` on
  the family is proved from `ResolvesBodyC.unique`, not assumed. Neither `R` nor a Core-code
  function appears in any statement.

**Premises.**
* **Source**, as in #9937: export names distinct, `callsOk fs`, and the structural depth caps
  `elabDepth ≤ 99999` and `depth + 2 ≤ Lower.dispatchFuel`. The caps are the production
  elaborator's and dispatcher's depth limits, not format sizes and not caller fuel.
* **Format limits (`u32`):** fewer than `2 ^ 32` functions (`hlen`). The function, export and code
  section contents of `ktreesPayload fs` (`hfun`, `hexp`, `hcode`) and the `name` content
  (`hname`) are within `u32` sizes. These are stated on the explicit payload, not discharged by
  fixed numbers.
* **Decoder limit, kept separate:** `multiOutput_decode`'s `maxLocals` premise holds outright,
  because family functions declare no locals (`kmfn` has `nl = 0`). It is therefore not a premise
  here.

**Not claimed.**
* A new validation result. The pipeline's own validation is part of `toOutput`; the decoded
  module's validity is the existing `ktreesMod_valid`.
* A general decompile theorem. `decompileBytes_parseBytes_ktreesText` is about
  `Convert.decompileBytes` only on the bytes this chain writes for the family.
* Name resolution beyond the round-trip spellings, or grammar coverage beyond the family.
* The `LCall` analogue (owned by other lanes).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-- **Resolution, then the writer, then the decoder**, for the `KTree` family. -/
theorem resolve_decode {fs : List (String × KFn)} (hcalls : callsOk fs = true)
    (hlen : fs.length < 2 ^ 32)
    (hfun : (funcContent (ktreesPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (ktreesPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (ktreesPayload fs).code bbs →
        (Binary.MultiFnFrame.codeContent (ktreesPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (kfs fs)) true).length + 5 < 2 ^ 32) :
    ∃ o b, Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ Binary.outputBytes o = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.resolve_decode hcalls hlen hfun hexp
    hcode hname

/-- **Source bytes to decoded module.** Production `parseBytes` reads the source text, and the
production pipeline, writer and Core decoder return the family's Wasm module. -/
theorem decode_parseBytes_ktreesText (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hfun : (funcContent (ktreesPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (ktreesPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (ktreesPayload fs).code bbs →
        (Binary.MultiFnFrame.codeContent (ktreesPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (kfs fs)) true).length + 5 < 2 ^ 32) :
    ∃ p o b, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
      Binary.outputBytes o = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.decode_parseBytes fs hnd hcalls hd hlen
    hfun hexp hcode hname

/-- **From the rendered AST**: production `Render.render (ktreesAst fs)` succeeds, and its UTF-8
reaches the family's Wasm module through the production parser, pipeline, writer and decoder. -/
theorem decode_render_ktreesAst (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hfun : (funcContent (ktreesPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (ktreesPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (ktreesPayload fs).code bbs →
        (Binary.MultiFnFrame.codeContent (ktreesPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (kfs fs)) true).length + 5 < 2 ^ 32) :
    ∃ txt p o b, Render.render (ktreesAst fs) = .ok txt ∧ parseBytes txt.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok o ∧ Binary.outputBytes o = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.decode_render fs hnd hcalls hd hlen
    hfun hexp hcode hname

/-- **Source text, bytes, and back to WAX.** The chain of `decode_parseBytes_ktreesText`, with
the parsed module equal to `ktreesAst fs` up to locations, and production
`Convert.decompileBytes` on the written bytes returning exactly `ktreesAst fs`
(`decompileBytes_ktreesMod_of_decode`, #9241). -/
theorem decompileBytes_parseBytes_ktreesText (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hfun : (funcContent (ktreesPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (ktreesPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (ktreesPayload fs).code bbs →
        (Binary.MultiFnFrame.codeContent (ktreesPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (kfs fs)) true).length + 5 < 2 ^ 32) :
    ∃ p o b, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ SameUpToLoc p (ktreesAst fs) ∧
      Pipeline.toOutput {} p = .ok o ∧ Binary.outputBytes o = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) ∧
      Convert.decompileBytes b = .ok (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.decompileBytes_parseBytes fs hnd hcalls
    hd hlen hfun hexp hcode hname

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes
