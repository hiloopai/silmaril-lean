module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallCycle

/-! # The `LCall` family from source text to bytes and back to WAX

`decompileBytes_render_lcAst_total` covers the direct-call family with declared locals and
writes at arbitrary expression depth. By `decode_render_lcAst_total`, the rendered source
parses to `p`, the pipeline produces `lcOutput fs`, and the writer emits bytes `b` that
decode to `lcMod fs`.

`CExprLCall.parseBytes_render_lcAst_same` identifies the parsed source with `lcAst fs` up to
locations. On these same bytes, `decompileBytes_of_decode_decompile` and `decompile_lcMod`
give exactly `Convert.decompileBytes b = .ok (lcAst fs)`.

The cycle requires `LCTyped fs`, distinct export names, and the `u32` bounds on the function
count and the function, export, code and name sections. Each function must also satisfy the
Core decoder's `maxLocals` limit. The original `decompileBytes_render_lcAst` keeps the
depth argument `hd` for existing callers.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-- At any expression depth, the rendered source parses up to locations and its compiled
bytes decompile to exactly `lcAst fs`. -/
theorem decompileBytes_render_lcAst_total (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup)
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
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallCycle.cycle_total fs ht hnd hlen hnl hfun hexp
    hcode hname

/-- Compatibility with the original depth-bounded cycle theorem. -/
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
      Convert.decompileBytes b = .ok (lcAst fs) := by
  have _ := hd
  exact decompileBytes_render_lcAst_total fs ht hnd hlen hnl hfun hexp hcode hname

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallCycle
