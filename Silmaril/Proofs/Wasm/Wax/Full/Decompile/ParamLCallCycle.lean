module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallDecompile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms

/-! Proofs for `Param/LCallCycle`. Only public headers are imported. -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallCycle

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

theorem cycle (fs : List (String × LCFn)) (ht : LCTyped fs)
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
  obtain ⟨s, p, b, hs, hp, ho, hb, hdec⟩ :=
    decode_render_lcAst fs ht hnd hd hlen hnl hfun hexp hcode hname
  obtain ⟨s', p', hs', hp', hsame⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  have hss : s' = s := by rw [hs] at hs'; exact (Except.ok.inj hs').symm
  subst hss
  have hpp : p' = p := by rw [hp] at hp'; exact (Except.ok.inj hp').symm
  subst hpp
  exact ⟨s', p', b, hs, hp, hsame, ho, hb, hdec, decompileBytes_of_decode_decompile hdec
    (decompile_lcMod fs hlen hnd ((lcTyped_iff fs).1 ht))⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallCycle
