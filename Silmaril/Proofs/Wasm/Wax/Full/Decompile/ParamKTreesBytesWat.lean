module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatRoundTrip.Thms
import all Init.Data.String.Defs

@[expose] public section

/-! # Proofs: KTree bytes through Wax and `.plain` WAT back to Core

* `bytes_wat_core`: any accepted bytes, to the decoded module.
* `encoded_wat_core`: the encoder's own bytes, re-encoded exactly.
* `bytes_wat_canonical`: any accepted bytes, re-encoded to `canonical? b`.
* `sample_*`, `padded_wat`: the kernel-checked padded sample, where the two differ.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Binaryen.Exe

theorem bytes_wat_core (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    {b : ByteArray} (hdec : Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    Convert.decompileBytes b = .ok (ktreesAst fs) ∧
      ∃ s, Render.render (ktreesAst fs) = .ok s ∧
        Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs) ∧
        CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) := by
  obtain ⟨s, _, hr, hc, hx⟩ := decompile_compileWat_readback_ktrees fs hlen hnd hcalls hd hn
  exact ⟨decompileBytes_ktreesMod_of_decode fs hlen hnd hcalls hdec, s, hr, hc, hx⟩

theorem encoded_wat_core (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hexport : kModExportBound fs < 2 ^ 32) (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (ktreesMod fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) ∧
      (∃ s, Render.render (ktreesAst fs) = .ok s ∧
        Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText fs)) ∧
      (CoreWat.textCore (ktreesWatText fs)).map encodeModule? = some (.ok bs) := by
  obtain ⟨bs, he⟩ := ktreesMod_encodeModule_ok fs hexport hcode
  obtain ⟨s, _, hr, hc, hx⟩ := decompile_compileWat_readback_ktrees fs hlen hnd hcalls hd hn
  refine ⟨bs, he, decompileBytes_ktreesMod_of_encoded fs hlen hnd hcalls he, ⟨s, hr, hc⟩, ?_⟩
  rw [hx, Option.map_some, he]

theorem bytes_wat_canonical (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    (hexport : kModExportBound fs < 2 ^ 32) (hcode : kModCodeBound fs < 2 ^ 32)
    {b : ByteArray} (hdec : Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    ∃ bs, Binary.Core.canonical? b = some bs ∧
      (CoreWat.textCore (ktreesWatText fs)).map encodeModule? = some (.ok bs) := by
  obtain ⟨bs, _, _, he, _, _, _, hall⟩ := bytesCanon_ktreesMod fs hlen hnd hcalls hd hexport hcode
  obtain ⟨_, hcan⟩ := hall b hdec
  obtain ⟨_, _, _, hx⟩ := (bytes_wat_core fs hlen hnd hcalls hd hn hdec).2
  exact ⟨bs, hcan, by rw [hx, Option.map_some, he]⟩

/-! ## The kernel-checked padded sample -/

theorem sample_len : ktreesSample.length < 2 ^ 32 := by decide

theorem sample_nodup : (ktreesSample.map Prod.fst).Nodup := by decide

theorem sample_callsOk : callsOk ktreesSample = true := by decide +kernel

theorem sample_depth : ∀ p ∈ ktreesSample, p.2.2.elabDepth ≤ 99998 := by decide +kernel

theorem sample_names : ∀ p ∈ ktreesSample, p.1.toUTF8.size < 2 ^ 32 := by decide +kernel

theorem padded_wat :
    Convert.decompileBytes ⟨ktreesSamplePaddedBytes.toArray⟩ = .ok (ktreesAst ktreesSample) ∧
      (∃ s, Render.render (ktreesAst ktreesSample) = .ok s ∧
        Pipeline.compileWat {} .plain s.toUTF8 = .ok (ktreesWatText ktreesSample)) ∧
      CoreWat.textCore (ktreesWatText ktreesSample) = some (ktreesMod ktreesSample) ∧
      (CoreWat.textCore (ktreesWatText ktreesSample)).map encodeModule? =
        some (.ok ktreesSampleBytes) := by
  obtain ⟨hb, s, hr, hc, hx⟩ := bytes_wat_core ktreesSample sample_len sample_nodup
    sample_callsOk sample_depth sample_names ktreesSamplePadded_decodeModule
  exact ⟨hb, ⟨s, hr, hc⟩, hx, by rw [hx, Option.map_some, ktreesSample_encodeModule]⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat
