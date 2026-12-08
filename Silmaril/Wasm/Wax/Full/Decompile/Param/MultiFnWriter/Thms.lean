module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter

/-! # The resolver's multi-function output through the production writer

`multiOutput fs R` is what production resolution returns on `multiLowered fs`
(`resolve_multiLowered_output`, #9886). It is the payload `multiPayload fs R` with the names
`multiNames fs` (function, local and type names) and the default encoding. This topic runs the
production writer `Binary.outputBytes` on that output, `name` section included, and reads the
bytes back with the certified Core decoder.

**`multiOutput_decode`**: under #9867's body invariant `ResolvesBodyC`, there are bytes `b` with
* `Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R)`;
* `Binary.outputBytes (multiOutput fs R) = .ok b`; and
* `Core.Decode.decodeModule b = .ok (multiMod fs C)`.

These are the bytes of the named output, not `Binary.moduleBytes` of the payload, and no
equation between the two is claimed. The writer emits a `name` section only for nonempty name
content; `multiNames fs` always lists two type names.

**Premises.**
* **Bodies:** each resolved body is in #9842's `CoreGrammar.Frag`, projects to its Core code
  `C f`, is hint-free, and mentions no data index.
* **Format limits:** fewer than `2 ^ 32` functions, and the function, export and code section
  contents and the `name` content within `u32` sizes. The code-section bound is stated for the
  bytes the writer emits for the bodies.
* **Decoder limit, kept separate:** every function has at most `Core.Decode.maxLocals` declared
  locals. This is the certified decoder's implementation limit, not a format limit.

No fuel is involved.

**From the premises:**
* The payload is a `Shell`.
* `Fits` is derived from the section sizes.
* The names are accepted by the writer (`NamesOk`, strictly increasing indices).
* The body bytes and their Core grammar come from `CoreGrammar.expr_core`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

theorem shell_multiPayload (fs : List (String × MFn)) (R : MFn → List BInstr) :
    Shell (multiPayload fs R) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.shell_multi fs R

theorem fits_multiPayload {fs : List (String × MFn)} {R : MFn → List BInstr} {bbs : List (List UInt8)}
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (multiPayload fs R)).length < 2 ^ 32)
    (hexp : (exportContent (multiPayload fs R)).length < 2 ^ 32)
    (hcode : (codeContent (multiPayload fs R) bbs).length < 2 ^ 32) :
    Fits (multiPayload fs R) bbs :=
  Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.fits_multi hlen hnl hfun hexp hcode

theorem namesOk_multiNames {fs : List (String × MFn)} (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hname : (nameContentBytes (multiNames fs) true).length < 2 ^ 32) :
    NamesOk (multiNames fs) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.namesOk_multi hlen hnl hname

theorem multiOutput_decode (fs : List (String × MFn)) (R : MFn → List BInstr)
    (C : MFn → List Silmaril.Wasm.Instr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2))
    (hfrag : ∀ p ∈ fs, Binary.CoreGrammar.Frag.list (R p.2) = true)
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2))
    (hhint : ∀ p ∈ fs, Binary.hasHints (R p.2) = false ∧ attachHints [] (R p.2) = .ok (R p.2))
    (hd : ∀ p ∈ fs, Silmaril.Wasm.Binary.Core.Expr.dataIdxs (C p.2) = [])
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (multiPayload fs R)).length < 2 ^ 32)
    (hexp : (exportContent (multiPayload fs R)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (multiPayload fs R).code bbs → (codeContent (multiPayload fs R) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames fs) true).length + 5 < 2 ^ 32) :
    ∃ b, Resolve.module_ {} (multiLowered fs) = .ok (multiOutput fs R) ∧
      Binary.outputBytes (multiOutput fs R) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (multiMod fs C) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.multiOutput_decode fs R C h hfrag hc hhint hd
    hlen hnl hfun hexp hcode hname

end Silmaril.Wasm.Wax.Full.Decompile.Param
