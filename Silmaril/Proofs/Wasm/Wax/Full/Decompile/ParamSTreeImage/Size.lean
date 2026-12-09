module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Sections.Thms

/-! # Necessity of the code-section size limit for the singleton writer

Isolate section 10 from a successful run. Its content is a vector with one size-prefixed
body; the body has a zero local-group count in front of the expression. -/

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary
open Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

private theorem body_eq {body : List Target.BInstr} {bb : List UInt8}
    (he : Binary.Decode.Emits (expr body) bb) :
    codeBody { locals := [], body := body } = pure { bytes := (0 :: bb).toArray } := by
  have hv : (vec (fun (x : Nat × Target.BValType) => do u32 x.1 "local count"; valType x.2)
      (coalesceLocals [])).run {} = .ok ((), { bytes := #[0] }) := by with_unfolding_all rfl
  unfold codeBody sub Binary.run
  simp only
  rw [StateT.run_bind, hv]
  simp only [bind, Except.bind]
  rw [he]
  simp [Except.map]

private def entry (o : Out) : Enc Unit := do u32 o.bytes.size "body size"; bytes o.bytes.toList

private theorem content_eq {bb : List UInt8} {o : Out}
    (h : Binary.run (vec entry [{ bytes := (0 :: bb).toArray }]) = .ok o) :
    o.bytes.size = (codeContent bb).length := by
  have hv : vec entry [{ bytes := (0 :: bb).toArray }] =
      (do u32 1 "vector length"; entry { bytes := (0 :: bb).toArray }; pure ()) := rfl
  have h1 : uleb 1 = [1] := by rw [uleb]; rfl
  rw [hv] at h
  unfold Binary.run entry at h
  by_cases hb : bb.length + 1 < 4294967296
  · simp [u32, u32?, hb, h1] at h
    change Except.ok { bytes := (#[1] ++ (uleb (bb.length + 1)).toArray) ++ (0 :: bb).toArray } =
      Except.ok o at h
    rw [← Except.ok.inj h]
    simp [codeContent, Nat.add_assoc]
  · simp [u32, u32?, hb, h1] at h
    contradiction

private def Succeeds (c : Enc Unit) : Prop := ∃ s t, c.run s = .ok ((), t)

private theorem succeeds_seq {c d : Enc Unit} (h : Succeeds (do c; d)) :
    Succeeds c ∧ Succeeds d := by
  obtain ⟨s, t, h⟩ := h
  rw [StateT.run_bind] at h
  cases hc : c.run s with
  | error _ => simp [hc, bind, Except.bind] at h
  | ok v =>
    obtain ⟨⟨⟩, u⟩ := v
    exact ⟨⟨s, u, hc⟩, ⟨u, t, by simpa [hc, bind, Except.bind] using h⟩⟩

theorem size_of_success {body : List Target.BInstr} {bb : List UInt8} {b : ByteArray}
    (he : Binary.Decode.Emits (expr body) bb) (hh : hasHints body = false)
    (ha : Target.attachHints [] body = .ok body) (hw : outputBytes (oneFuncOut body) = .ok b) :
    (codeContent bb).length < 2 ^ 32 := by
  have h : Succeeds (output (oneFuncOut body)) := by
    cases hr : (output (oneFuncOut body)).run {} with
    | error _ => simp [outputBytes, Binary.run, hr, Except.map] at hw
    | ok v => exact ⟨{}, v.2, hr⟩
  simp [output, oneFuncOut, oneFuncPayload, hh, ha, body_eq he, codeMetadataSection,
    hintPayloads] at h
  -- Skip the header, type, function and export sections; take code, not names.
  iterate 4 replace h := (succeeds_seq h).2
  have hs : Succeeds (sect 10 (vec entry [{ bytes := (0 :: bb).toArray }])) :=
    (succeeds_seq h).1
  obtain ⟨_, _, hs⟩ := hs
  obtain ⟨o, ho, hsz, _⟩ := Binary.Decode.sect_ok hs
  exact content_eq ho ▸ hsz

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeImage
