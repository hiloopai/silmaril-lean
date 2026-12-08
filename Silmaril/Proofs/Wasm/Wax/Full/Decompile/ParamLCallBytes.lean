module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallFrag.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms

/-! Proofs for `Param/LCallBytes`. Only public headers are imported. -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallBytesP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-- A body resolver for the family, chosen by member; it is `[]` off the family. -/
noncomputable def lR (fs : List (String × LCFn)) (m : MFn) : List Target.BInstr :=
  open Classical in
  if h : ∃ p ∈ fs, p.2.toM = m then lcBcode (Classical.choose h).2 else []

/-- **Agreement on members, from resolver uniqueness.** -/
theorem lR_mem {fs : List (String × LCFn)}
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) {p} (hp : p ∈ fs) :
    lR fs p.2.toM = lcBcode p.2 := by
  have h : ∃ q ∈ fs, q.2.toM = p.2.toM := ⟨p, hp, rfl⟩
  simp only [lR, h, ↓reduceDIte]
  obtain ⟨hq, he⟩ := Classical.choose_spec h
  have h1 := resolvesBodyC_toM _ (hc _ hq)
  have h2 := resolvesBodyC_toM _ (hc _ hp)
  rw [he] at h1
  exact ResolvesBodyC.unique h1 h2

/-- The Core code the decoder returns, chosen by member. -/
noncomputable def lC (fs : List (String × LCFn)) (m : MFn) : List Silmaril.Wasm.Instr :=
  match Bridge.toCoreInstrs (lR fs m) with
  | .ok c => c
  | .error _ => []

theorem toCore_mem {fs : List (String × LCFn)}
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) (hlen : fs.length < 2 ^ 32) {p}
    (hp : p ∈ fs) :
    Bridge.toCoreInstrs (lR fs p.2.toM) = .ok (lcCode p.2) ∧ lC fs p.2.toM = lcCode p.2 := by
  have h := toCore_lcBcode (Nat.le_of_lt hlen) _ (hc _ hp)
  refine ⟨by rw [lR_mem hc hp]; exact h, ?_⟩
  simp only [lC, lR_mem hc hp, h]

theorem output_eq {fs : List (String × LCFn)}
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    multiOutput (lcFns fs) (lR fs) = lcOutput fs := by
  simp only [multiOutput, lcOutput, multiPayload_lcFns fs (lR fs) fun p hp => lR_mem hc hp]

theorem mod_eq {fs : List (String × LCFn)}
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) (hlen : fs.length < 2 ^ 32) :
    multiMod (lcFns fs) (lC fs) = lcMod fs := by
  simp only [multiMod, lcMod, lcFns, List.map_map, List.zipIdx_map]
  congr 1
  exact List.map_congr_left fun p hp => by
    have h := (toCore_mem hc hlen hp).2
    simp only [LCFn.toM] at h
    simp [mfnFunc, h, LCFn.toM]

/-- **The resolved family through the writer and the decoder.** -/
theorem resolve_decode {fs : List (String × LCFn)}
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) (hlen : fs.length < 2 ^ 32)
    (hnl : ∀ p ∈ fs, p.2.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals)
    (hfun : (funcContent (lcPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (lcPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (lcPayload fs).code bbs → (codeContent (lcPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (lcFns fs)) true).length + 5 < 2 ^ 32) :
    Resolve.module_ {} (multiLowered (lcFns fs)) = .ok (lcOutput fs) ∧
      ∃ b, Binary.outputBytes (lcOutput fs) = .ok b ∧
        Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) := by
  have hpay := multiPayload_lcFns fs (lR fs) fun p hp => lR_mem hc hp
  have hmem : ∀ q ∈ lcFns fs, ∃ p ∈ fs, q = (p.1, p.2.toM) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨p, hp, rfl⟩
  have hkl : (lcFns fs).length = fs.length := List.length_map _
  obtain ⟨b, hr, hb, hd⟩ := multiOutput_decode (lcFns fs) (lR fs) (lC fs)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [lR_mem hc hp, hkl]
      exact resolvesBodyC_toM _ (hc _ hp))
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [lR_mem hc hp]; exact frag_lcBcode _)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [(toCore_mem hc hlen hp).2]; exact (toCore_mem hc hlen hp).1)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [lR_mem hc hp]; exact Binary.CoreGrammar.Frag.hintFree (frag_lcBcode _))
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [(toCore_mem hc hlen hp).2]
      exact Binary.CoreGrammar.Frag.dataIdxs (frag_lcBcode _)
        (toCore_lcBcode (Nat.le_of_lt hlen) _ (hc _ hp)))
    (by rw [hkl]; exact hlen)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      exact hnl p hp)
    (by rw [hpay]; exact hfun) (by rw [hpay]; exact hexp) (by rw [hpay]; exact hcode) hname
  rw [output_eq hc] at hr hb
  exact ⟨hr, b, hb, by rw [hd, mod_eq hc hlen]⟩

theorem decode_render (fs : List (String × LCFn)) (ht : LCTyped fs)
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
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (lcMod fs) := by
  obtain ⟨s, p, hr, hp, ho⟩ := toOutput_parseBytes_render_lcAst fs ht hnd hd
  obtain ⟨-, b, hb, hdec⟩ :=
    resolve_decode (fun _ hq => ht.callsBelow hq) hlen hnl hfun hexp hcode hname
  exact ⟨s, p, b, hr, hp, ho, hb, hdec⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallBytesP
