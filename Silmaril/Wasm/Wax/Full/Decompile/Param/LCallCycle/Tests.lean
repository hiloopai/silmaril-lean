module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Tests
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Tests

/-! # Public statements and a concrete round trip for `LCallCycle`

The statement tests cover arbitrary function lists and the original named `hd` argument.

`good` has two mutually recursive `i32` functions, `f` with one declared local and `g` with none.
* `decompile_good`: a kernel-checked instance of `decompileBytes_render_lcAst` with every premise
  discharged, the same way as `LCallBytesTests.decode_render_good` (whose `hcode_good` and
  `multiNames_good` are reused).
* `#guard` (interpreter only; evidence on the sample, not a proof): the full production chain on
  the rendered text (render, `parseBytes`, `toOutput`, `outputBytes`, `decompileBytes`) returns an
  AST equal to `lcAst good` by the AST's structural `==`, as in `LCallDecompile/Tests`. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycleTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests
open Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytesTests
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

example : ∀ (fs : List (String × LCFn)), LCTyped fs → (fs.map Prod.fst).Nodup →
    fs.length < 2 ^ 32 →
    (∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) →
    (funcContent (lcPayload fs)).length < 2 ^ 32 →
    (exportContent (lcPayload fs)).length < 2 ^ 32 →
    (∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32) →
    (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32 →
    ∃ s p b, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      SameUpToLoc p (lcAst fs) ∧ Pipeline.toOutput {} p = .ok (lcOutput fs) ∧
      Binary.outputBytes (lcOutput fs) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) ∧
      Convert.decompileBytes b = .ok (lcAst fs) :=
  @LCallCycle.decompileBytes_render_lcAst_total

example (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel)
    (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Binary.Decode.Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32) :
    ∃ s p b, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      SameUpToLoc p (lcAst fs) ∧ Pipeline.toOutput {} p = .ok (lcOutput fs) ∧
      Binary.outputBytes (lcOutput fs) = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) ∧
      Convert.decompileBytes b = .ok (lcAst fs) :=
  LCallCycle.decompileBytes_render_lcAst fs ht hnd (hd := hd) hlen hnl hfun hexp hcode hname

/-- **Source text to bytes and back to WAX** at this instance, every premise discharged. -/
theorem decompile_good : ∃ s p b, Render.render (lcAst good) = .ok s ∧
    parseBytes s.toUTF8 = .ok p ∧ SameUpToLoc p (lcAst good) ∧
    Pipeline.toOutput {} p = .ok (lcOutput good) ∧ Binary.outputBytes (lcOutput good) = .ok b ∧
    Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod good) ∧
    Convert.decompileBytes b = .ok (lcAst good) :=
  LCallCycle.decompileBytes_render_lcAst good typed_good (by decide) (by decide) (by decide)
    (by decide)
    (by rw [show (funcContent (lcPayload good)).length = 3 by kernel_rfl]; decide)
    (by rw [show (exportContent (lcPayload good)).length = 9 by kernel_rfl]; decide) hcode_good
    (by rw [multiNames_good, show (nameContentBytes namesGood true).length = 58 by kernel_rfl]
        decide)

/-- Production render, parse, pipeline and writer, then `Convert.decompileBytes`; `true` when the
decompiled AST is `lcAst fs` by the AST's structural `==`. -/
def cycles (fs : List (String × LCFn)) : Bool :=
  match Render.render (lcAst fs) with
  | .error _ => false
  | .ok s => match parseBytes s.toUTF8 with
    | .error _ => false
    | .ok p => match Pipeline.toOutput {} p with
      | .error _ => false
      | .ok o => match Binary.outputBytes o with
        | .error _ => false
        | .ok b => match Convert.decompileBytes b with
          | .ok a => a == lcAst fs
          | .error _ => false

#guard cycles good

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycleTests
