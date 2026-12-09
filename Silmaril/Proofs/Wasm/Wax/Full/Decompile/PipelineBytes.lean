module

public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

/-! # Proofs: Core pipeline equations and byte closure -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.PipelineBytes

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

theorem sourcePrefix_stages {m : Wasm.Module} {p : Module Loc} (h : sourcePrefix m = .ok p) :
    ∃ d s, Convert.decompile m = .ok d ∧ Render.render d = .ok s ∧ parseString s = .ok p := by
  unfold sourcePrefix at h
  cases hd : Convert.decompile m with
  | error e => simp [hd, Except.mapError, bind, Except.bind] at h
  | ok d =>
    cases hr : Render.render d with
    | error e => simp [hd, hr, Except.mapError, bind, Except.bind] at h
    | ok s =>
      cases hp : parseString s with
      | error e => simp [hd, hr, hp, Except.mapError, bind, Except.bind] at h
      | ok p' =>
        simp [hd, hr, hp, Except.mapError, bind, Except.bind] at h
        subst h
        exact ⟨d, s, rfl, hr, hp⟩

theorem pipeline_stages {m m' : Wasm.Module} (h : pipeline m = .ok m') :
    ∃ p, sourcePrefix m = .ok p ∧ compileCore p = .ok m' := by
  unfold pipeline at h
  cases hs : sourcePrefix m with
  | error e => rw [hs] at h; cases h
  | ok p => rw [hs] at h; exact ⟨p, rfl, h⟩

theorem decode?_of_decodeModule {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.Decode.decodeModule b = .ok m) : Binary.Core.decode? b = some m := by
  simp [Binary.Core.decode?, h]

theorem decodeModule_of_decode? {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.decode? b = some m) : Binary.Core.Decode.decodeModule b = .ok m := by
  unfold Binary.Core.decode? at h
  split at h <;> simp_all

theorem decompile_of_decompileBytes {b : ByteArray} {m : Wasm.Module} {d : Module Loc}
    (hb : Binary.Core.Decode.decodeModule b = .ok m) (h : Convert.decompileBytes b = .ok d) :
    Convert.decompile m = .ok d := by
  unfold Convert.decompileBytes at h
  cases hin : Input.ofBytes b with
  | error e => rw [hin] at h; cases h
  | ok v =>
    rw [hin] at h
    have hv := Input.ofBytes_ok hin
    rw [hb] at hv
    cases hv
    exact h

theorem bytes_of_pipeline {m m' : Wasm.Module} {b : ByteArray} (hpl : pipeline m = .ok m')
    (hb : Binary.Core.Decode.decodeModule b = .ok m) :
    ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ compileCore p = .ok m' := by
  obtain ⟨p, hs, hc⟩ := pipeline_stages hpl
  obtain ⟨d, s, hd, hr, hp⟩ := sourcePrefix_stages hs
  exact ⟨d, s, p, decompileBytes_of_decode_decompile hb hd, hr, hp, hc⟩

theorem pipeline_of_bytes {m m' : Wasm.Module} {b : ByteArray}
    (hb : Binary.Core.Decode.decodeModule b = .ok m)
    (h : ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ compileCore p = .ok m') : pipeline m = .ok m' := by
  obtain ⟨d, s, p, hd, hr, hp, hc⟩ := h
  have hs := sourcePrefix_of_stages m d s p (decompile_of_decompileBytes hb hd) hr hp
  unfold pipeline
  rw [hs]
  exact hc

theorem bytesClosed_of_pipeline {m : Wasm.Module} (hpl : pipeline m = .ok m) : BytesClosed m := by
  intro b hb
  obtain ⟨d, s, p, hd, hr, hp, hc⟩ := bytes_of_pipeline hpl hb
  refine ⟨d, s, p, hd, hr, hp, hc, by rw [hc]; rfl, ?_⟩
  simp [Binary.Core.canonical?, decode?_of_decodeModule hb]

theorem pipeline_of_bytesClosed {m : Wasm.Module} {b : ByteArray} (h : BytesClosed m)
    (hb : Binary.Core.Decode.decodeModule b = .ok m) : pipeline m = .ok m := by
  obtain ⟨d, s, p, hd, hr, hp, hc, -⟩ := h b hb
  exact pipeline_of_bytes hb ⟨d, s, p, hd, hr, hp, hc⟩

theorem bytesClosed_encoded {m : Wasm.Module} {b : ByteArray} {bs : List UInt8}
    (h : BytesClosed m) (hb : Binary.Core.Decode.decodeModule b = .ok m)
    (henc : Binaryen.Exe.encodeModule? m = .ok bs) :
    ∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ compileCore p = .ok m ∧
      (compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs ∧
      Binary.Core.canonical? b = some bs := by
  obtain ⟨d, s, p, hd, hr, hp, hc, hre, hcan⟩ := h b hb
  refine ⟨d, s, p, hd, hr, hp, hc, hre.trans henc, ?_⟩
  rw [hcan, henc]; rfl

theorem bytesFixpoint {m : Wasm.Module} {bs : List UInt8} (h : BytesClosed m)
    (henc : Binaryen.Exe.encodeModule? m = .ok bs) (hmax : Binary.Core.WithinLocalsLimit m) :
    Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok m ∧
      ∃ d s p, Convert.decompileBytes ⟨bs.toArray⟩ = .ok d ∧ Render.render d = .ok s ∧
        parseString s = .ok p ∧ compileCore p = .ok m ∧
        (compileCore p >>= Binaryen.Exe.encodeModule?) = .ok bs ∧
        Binary.Core.canonical? ⟨bs.toArray⟩ = some bs := by
  have hb := decodeModule_of_decode? (Binary.Core.decode?_encodeModule? henc hmax)
  obtain ⟨d, s, p, hd, hr, hp, hc, hre, hcan⟩ := h _ hb
  refine ⟨hb, d, s, p, hd, hr, hp, hc, hre.trans henc, ?_⟩
  rw [hcan, henc]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.PipelineBytes
