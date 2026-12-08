module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSourceKTreesBytes

/-! # From `KTree` source text to Wasm bytes and back

`decompileBytes_parseBytes_ktreesText_total` follows production `parseBytes`,
`Pipeline.toOutput {}` and `Binary.outputBytes` on the renderer's `ktreesText fs`.
The parsed module agrees with `ktreesAst fs` up to locations. The Core decoder returns
`ktreesMod fs`, and `Convert.decompileBytes` returns exactly `ktreesAst fs` on the same
bytes. The family exports in field order.

`decode_parseBytes_ktreesText_total` and `decode_render_ktreesAst_total` stop at the
decoded module. `resolve_decode` identifies the resolver output and applies
`multiOutput_decode`. Resolver uniqueness identifies each resolved body with `KTree.bcode`.
The last step of the round trip uses `decompileBytes_ktreesMod_of_decode`.

The source statements require distinct export names and well-typed calls at any expression
depth. The original statements retain their `hd` argument for compatibility.

The function count and the function, export and code section lengths must each be below
`2 ^ 32`. The code bound covers every list of emitted body bytes. The name content length
plus five must also be below `2 ^ 32`. The decoder's separate `maxLocals` bound holds
because these functions declare zero locals.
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
theorem decode_parseBytes_ktreesText_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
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
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.decode_parseBytes_total fs hnd hcalls
    hlen hfun hexp hcode hname

/-- Production `Render.render (ktreesAst fs)` succeeds, and its UTF-8
reaches the family's Wasm module through the production parser, pipeline, writer and decoder. -/
theorem decode_render_ktreesAst_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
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
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.decode_render_total fs hnd hcalls hlen
    hfun hexp hcode hname

/-- **Source text, bytes, and back to WAX.** The chain of `decode_parseBytes_ktreesText_total`, with
the parsed module equal to `ktreesAst fs` up to locations, and production
`Convert.decompileBytes` on the written bytes returning exactly `ktreesAst fs`
(`decompileBytes_ktreesMod_of_decode`). -/
theorem decompileBytes_parseBytes_ktreesText_total (fs : List (String × KFn))
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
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
  Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.decompileBytes_parseBytes_total fs hnd
    hcalls hlen hfun hexp hcode hname

/-! ## Compatibility with the bounded statements -/

/-- Bounded form of `decode_parseBytes_ktreesText_total`. -/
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

/-- Bounded form of `decode_render_ktreesAst_total`. -/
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

/-- Bounded form of `decompileBytes_parseBytes_ktreesText_total`. -/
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
