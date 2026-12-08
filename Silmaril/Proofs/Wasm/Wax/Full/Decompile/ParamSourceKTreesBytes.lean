module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms

/-! Proofs for `Param/SourceKTreesBytes`. Only public headers are imported. -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)

/-- Every call is below the family's length. -/
theorem callsBelow_mem {fs : List (String × KFn)} (hcalls : callsOk fs = true) {p}
    (hp : p ∈ fs) : p.2.2.callsBelow fs.length = true := by
  have h := List.all_eq_true.1 hcalls p hp
  simpa using callsBelow_of_callsOk p.2.2 h

/-- A body resolver for the family, chosen by member; it is `[]` off the family. -/
noncomputable def kR (fs : List (String × KFn)) (m : MFn) : List Target.BInstr :=
  open Classical in
  if h : ∃ p ∈ fs, kmfn p.2 = m then (Classical.choose h).2.2.bcode else []

/-- **Agreement on members, from resolver uniqueness.** -/
theorem kR_mem {fs : List (String × KFn)} (hcalls : callsOk fs = true) {p}
    (hp : p ∈ fs) : kR fs (kmfn p.2) = p.2.2.bcode := by
  have h : ∃ q ∈ fs, kmfn q.2 = kmfn p.2 := ⟨p, hp, rfl⟩
  simp only [kR, h, ↓reduceDIte]
  obtain ⟨hq, he⟩ := Classical.choose_spec h
  have h1 := KTree.resolvesBodyC_bcode (le_refl 2) _ (callsBelow_mem hcalls hq)
  have h2 := KTree.resolvesBodyC_bcode (le_refl 2) _ (callsBelow_mem hcalls hp)
  have hb : (Classical.choose h).2.2.tcode = p.2.2.tcode := congrArg MFn.body he
  rw [hb] at h1
  exact ResolvesBodyC.unique h1 h2

/-- The Core code the decoder returns, chosen by member. -/
noncomputable def kC (fs : List (String × KFn)) (m : MFn) : List Silmaril.Wasm.Instr :=
  match Bridge.toCoreInstrs (kR fs m) with
  | .ok c => c
  | .error _ => []

theorem toCore_mem {fs : List (String × KFn)} (hcalls : callsOk fs = true)
    (hlen : fs.length < 2 ^ 32) {p} (hp : p ∈ fs) :
    Bridge.toCoreInstrs (kR fs (kmfn p.2)) = .ok p.2.2.code ∧ kC fs (kmfn p.2) = p.2.2.code := by
  have h := KTree.toCore_bcode (Nat.le_of_lt hlen) _ (callsBelow_mem hcalls hp)
  refine ⟨by rw [kR_mem hcalls hp]; exact h, ?_⟩
  simp only [kC, kR_mem hcalls hp, h]

theorem payload_eq {fs : List (String × KFn)} (hcalls : callsOk fs = true) :
    multiPayload (kfs fs) (kR fs) = ktreesPayload fs := by
  simp only [multiPayload, ktreesPayload, kfs, List.map_map, Target.Module.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun p hp => ?_, trivial⟩
  have h := kR_mem hcalls hp
  simp only [kmfn] at h ⊢
  simp [h]

theorem mod_eq {fs : List (String × KFn)} (hcalls : callsOk fs = true)
    (hlen : fs.length < 2 ^ 32) : multiMod (kfs fs) (kC fs) = ktreesMod fs := by
  simp only [multiMod, ktreesMod, kfs, List.map_map, List.zipIdx_map]
  congr 1
  exact List.map_congr_left fun p hp => by
    have h := (toCore_mem hcalls hlen hp).2
    simp only [kmfn] at h ⊢
    simp [mfnFunc, kfnFunc, h]

/-- **The resolved family through the writer and the decoder.** -/
theorem resolve_decode {fs : List (String × KFn)} (hcalls : callsOk fs = true)
    (hlen : fs.length < 2 ^ 32)
    (hfun : (funcContent (ktreesPayload fs)).length < 2 ^ 32)
    (hexp : (exportContent (ktreesPayload fs)).length < 2 ^ 32)
    (hcode : ∀ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb)
      (ktreesPayload fs).code bbs →
        (Binary.MultiFnFrame.codeContent (ktreesPayload fs) bbs).length < 2 ^ 32)
    (hname : (nameContentBytes (multiNames (kfs fs)) true).length + 5 < 2 ^ 32) :
    ∃ o b, Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ Binary.outputBytes o = .ok b ∧
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) := by
  have hpay := payload_eq hcalls
  have hmem : ∀ q ∈ kfs fs, ∃ p ∈ fs, q = (p.1, kmfn p.2) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨p, hp, rfl⟩
  have hkl : (kfs fs).length = fs.length := List.length_map _
  obtain ⟨b, hr, hb, hd⟩ := multiOutput_decode (kfs fs) (kR fs) (kC fs)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [kR_mem hcalls hp, hkl]
      exact KTree.resolvesBodyC_bcode (le_refl 2) _ (callsBelow_mem hcalls hp))
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [kR_mem hcalls hp]; exact KTree.frag_bcode _)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [(toCore_mem hcalls hlen hp).2]; exact (toCore_mem hcalls hlen hp).1)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [kR_mem hcalls hp]; exact Binary.CoreGrammar.Frag.hintFree (KTree.frag_bcode _))
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      rw [(toCore_mem hcalls hlen hp).2]
      exact Binary.CoreGrammar.Frag.dataIdxs (KTree.frag_bcode _)
        (KTree.toCore_bcode (Nat.le_of_lt hlen) _ (callsBelow_mem hcalls hp)))
    (by rw [hkl]; exact hlen)
    (fun q hq => by
      obtain ⟨p, _, rfl⟩ := hmem q hq
      exact Nat.zero_le _)
    (by rw [hpay]; exact hfun) (by rw [hpay]; exact hexp) (by rw [hpay]; exact hcode) hname
  refine ⟨_, b, ?_, hb, by rw [hd, mod_eq hcalls hlen]⟩
  rw [ktreesLowered_eq_multi]; exact hr

theorem decode_parseBytes_total (fs : List (String × KFn))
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
      Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) := by
  obtain ⟨p, o, hp, ho, hr⟩ := SourceKTrees.toOutput_parseBytes_ktreesText_total fs hnd hcalls
  obtain ⟨o', b, hr', hb, hdec⟩ := resolve_decode hcalls hlen hfun hexp hcode hname
  have : o = o' := by rw [hr] at hr'; exact Except.ok.inj hr'
  subst this
  exact ⟨p, o, b, hp, ho, hb, hdec⟩

theorem decode_render_total (fs : List (String × KFn))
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
  let ⟨p, o, b, hp, ho, hb, hdec⟩ :=
    decode_parseBytes_total fs hnd hcalls hlen hfun hexp hcode hname
  ⟨_, p, o, b, render_ktreesAst fs, hp, ho, hb, hdec⟩

theorem decompileBytes_parseBytes_total (fs : List (String × KFn))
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
      Convert.decompileBytes b = .ok (ktreesAst fs) := by
  obtain ⟨p, o, b, hp, ho, hb, hdec⟩ :=
    decode_parseBytes_total fs hnd hcalls hlen hfun hexp hcode hname
  obtain ⟨p', hp', hs⟩ := parseBytes_ktreesText fs
  have : p' = p := by rw [hp] at hp'; exact (Except.ok.inj hp').symm
  subst this
  exact ⟨p', o, b, hp, hs, ho, hb, hdec,
    decompileBytes_ktreesMod_of_decode fs hlen hnd hcalls hdec⟩

/-! ## Compatibility with the bounded statements -/

theorem decode_parseBytes (fs : List (String × KFn))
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
  let _ := hd
  decode_parseBytes_total fs hnd hcalls hlen hfun hexp hcode hname

theorem decode_render (fs : List (String × KFn))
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
  let _ := hd
  decode_render_total fs hnd hcalls hlen hfun hexp hcode hname

theorem decompileBytes_parseBytes (fs : List (String × KFn))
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
  let _ := hd
  decompileBytes_parseBytes_total fs hnd hcalls hlen hfun hexp hcode hname

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.SourceKTreesBytes
