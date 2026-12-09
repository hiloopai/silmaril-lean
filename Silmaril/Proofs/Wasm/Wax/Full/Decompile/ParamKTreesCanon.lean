module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

/-! # Proofs: canonicalization of accepted `KTree` encodings through compile-back -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem decodeModule_of_decode {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.decode? b = some m) : Binary.Core.Decode.decodeModule b = .ok m := by
  unfold Binary.Core.decode? at h
  split at h
  · cases h; assumption
  · cases h

theorem decode_of_decodeModule {b : ByteArray} {m : Wasm.Module}
    (h : Binary.Core.Decode.decodeModule b = .ok m) : Binary.Core.decode? b = some m := by
  simp [Binary.Core.decode?, h]

theorem bind_ok {α : Type} (x : α) (f : α → Except String (List UInt8)) :
    (Except.ok x >>= f : Except String (List UInt8)) = f x := rfl

/-- The general fixed point, with the bind to the encoder stated. -/
theorem bytesFixpoint (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs txt p, encodeModule? (ktreesMod fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (ktreesAst fs) ∧
      Render.render (ktreesAst fs) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs := by
  obtain ⟨bs, txt, p, he, hdb, hr, hp, hc⟩ :=
    bytesRoundTrip_ktreesMod fs hlen hnd hcalls hd hexport hcode
  exact ⟨bs, txt, p, he, hdb, hr, hp, by rw [hc, bind_ok]; exact he⟩

/-- Canonicalization of every accepted encoding. -/
theorem bytesCanon (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hexport : kModExportBound fs < 2 ^ 32)
    (hcode : kModCodeBound fs < 2 ^ 32) :
    ∃ bs txt p, encodeModule? (ktreesMod fs) = .ok bs ∧
      Render.render (ktreesAst fs) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs ∧
      ∀ b : ByteArray, Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs) →
        Convert.decompileBytes b = .ok (ktreesAst fs) ∧ Binary.Core.canonical? b = some bs := by
  obtain ⟨bs, txt, p, he, -, hr, hp, hc⟩ := bytesFixpoint fs hlen hnd hcalls hd hexport hcode
  refine ⟨bs, txt, p, he, hr, hp, hc, fun b hb => ⟨?_, ?_⟩⟩
  · exact decompileBytes_ktreesMod_of_decode fs hlen hnd hcalls hb
  · exact Binary.Core.canonical?_eq_some_iff.mpr ⟨_, decode_of_decodeModule hb, he⟩

/-! ## The padded sample -/

theorem padded_ne : ktreesSamplePaddedBytes ≠ ktreesSampleBytes := by decide

theorem padded_canonical_check :
    ((Binary.Core.decode? ⟨ktreesSamplePaddedBytes.toArray⟩).bind
      fun m => (encodeModule? m).toOption) = some ktreesSampleBytes := by
  decide +kernel

theorem padded_canonical :
    Binary.Core.canonical? ⟨ktreesSamplePaddedBytes.toArray⟩ = some ktreesSampleBytes :=
  padded_canonical_check

theorem padded_decodeModule :
    Binary.Core.Decode.decodeModule ⟨ktreesSamplePaddedBytes.toArray⟩ =
      .ok (ktreesMod ktreesSample) := by
  obtain ⟨m, hm, he⟩ := Binary.Core.canonical?_eq_some_iff.mp padded_canonical
  have := Binary.Core.encodeModule?_injective he ktreesSample_encodeModule
  subst this
  exact decodeModule_of_decode hm

/-- The padded bytes go through the production pipeline to the encoder's bytes, not to
themselves. -/
theorem padded_pipeline :
    ∃ txt p, Convert.decompileBytes ⟨ktreesSamplePaddedBytes.toArray⟩ =
        .ok (ktreesAst ktreesSample) ∧
      Render.render (ktreesAst ktreesSample) = .ok txt ∧ parseString txt = .ok p ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok ktreesSampleBytes := by
  obtain ⟨txt, p, -, hr, hp, hc⟩ := ktreesSample_bytesFixpoint
  refine ⟨txt, p, ?_, hr, hp, hc⟩
  exact decompileBytes_ktreesMod_of_decode _ (by decide) (by decide) (by decide +kernel)
    padded_decodeModule

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCanon
