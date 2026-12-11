module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Source
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Encode

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
open Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binaryen.Exe

variable (ms : List Wasm.MemoryType) (gs : List Cell)

private theorem payload : ∃ o, Resolve.module_ {} (lowered ms gs) = .ok o ∧
    Bridge.toTarget (core ms gs) = .ok o.payload := by
  simpa [text, lowered, Param.MemPrefix.named, Function.comp_def] using
    resolve (ms.zipIdx.map Param.MemPrefix.named)
      (gs.zipIdx.map fun x => (some (Convert.globalName x.2), x.1))

public theorem compile (hv : ∀ mt ∈ ms, mt.Valid) (p : Module Loc)
    (hp : relocModule Loc.dummy p = ast ms gs) :
    RoundTrip.compileCore p = .ok (core ms gs) := by
  obtain ⟨o, ho, ht⟩ := payload ms gs
  simp only [RoundTrip.compileCore, located ms gs hv p hp, ho, Bridge.toCoreModule_toTarget ht,
    bind, Except.bind]
  rfl

public theorem pipeline_iff :
    RoundTrip.pipeline (core ms gs) = .ok (core ms gs) ↔ ∀ mt ∈ ms, mt.Valid := by
  constructor
  · intro h
    by_contra hn
    have bad : ¬ Wasm.Validation.ModuleValid (core ms gs) := fun h =>
      hn ((validates_iff ms gs).mp (Wasm.Validation.validate?_isSome_iff.mpr h))
    rw [RoundTrip.pipeline, RoundTrip.sourcePrefix, Sections.decompile_invalid bad] at h
    contradiction
  · intro hv
    obtain ⟨o, ho, ht⟩ := payload ms gs
    exact Sections.pipeline (fields ms gs hv) (readable ms gs) fun p hp =>
      ⟨_, o, located ms gs hv p hp, ho, ht⟩

public theorem stages (hv : ∀ mt ∈ ms, mt.Valid) :
    let m := core ms gs
    let d := ast ms gs
    Convert.decompile m = .ok d ∧ RoundTrip.compileCore d = .ok m ∧
    ∃ s p o, Render.render d = .ok s ∧ parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = d ∧ Lower.lowerModule p = .ok (lowered ms gs) ∧
      Resolve.module_ {} (lowered ms gs) = .ok o ∧ Bridge.toTarget m = .ok o.payload ∧
      Bridge.toCoreModule o.payload = .ok (m, Bridge.Layout.plain m) ∧
      (Bridge.validateCore? o.payload).isSome ∧ RoundTrip.compileCore p = .ok m ∧
      ∀ b : ByteArray, Encodes b.data.toList m →
        Decode.decodeModule b = .ok m ∧ Bridge.decodeTarget b = .ok o.payload ∧
        Convert.decompileBytes b = .ok d := by
  intro m d
  have hf := fields ms gs hv
  obtain ⟨s, p, hs, hp, he, _⟩ := Sections.source hf (readable ms gs)
  obtain ⟨o, ho, ht⟩ := payload ms gs
  have hd : relocModule Loc.dummy d = d := by
    unfold d; rw [← he, relocModule_relocModule]
  refine ⟨Sections.decompile_iff.mpr hf, compile ms gs hv _ hd, s, p, o, hs, hp, hp, he,
    located ms gs hv p he, ho, ht, Bridge.toCoreModule_toTarget ht, ?_, compile ms gs hv p he, ?_⟩
  · rw [Bridge.validateCore?_toTargetModule (l := Bridge.Layout.plain m) (m := m) ht]
    exact (validates_iff ms gs).mpr hv
  · intro b hb
    have lim : WithinLocalsLimit m := by simp [WithinLocalsLimit, m, core]
    exact ⟨Decode.decodeModule_complete hb lim, Bridge.decodeTarget_of_encodes hb lim ht,
      Sections.decompileBytes_iff.mpr ⟨m, hb, lim, hf⟩⟩

public theorem grammar (hv : ∀ mt ∈ ms, mt.Valid) (b : ByteArray)
    (he : Encodes b.data.toList (core ms gs)) :
    ∃ s p, Convert.decompileBytes b = .ok (ast ms gs) ∧
      Render.render (ast ms gs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = ast ms gs ∧ RoundTrip.compileCore p = .ok (core ms gs) ∧
      ∀ bs, ((RoundTrip.compileCore p >>= encodeModule?) = .ok bs ↔ canonical? b = some bs) ∧
        (canonical? b = some bs ↔ Fits ms gs ∧ bs = bytes ms gs) := by
  have hf := fields ms gs hv
  obtain ⟨s, p, hs, hp, hr, _⟩ := Sections.source hf (readable ms gs)
  have lim : WithinLocalsLimit (core ms gs) := by simp [WithinLocalsLimit, core]
  have hc := compile ms gs hv p hr
  refine ⟨s, p, Sections.decompileBytes_iff.mpr ⟨_, he, lim, hf⟩, hs, hp, hr, hc, fun bs => ?_⟩
  have hk : canonical? b = (encodeModule? (core ms gs)).toOption := by
    rw [canonical?, decode?_complete he lim]; rfl
  have hb {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
  rw [hk, toOption_eq_some_iff, hc, hb]
  exact ⟨Iff.rfl, encode_iff ms gs hv bs⟩

public theorem fixpoint (hv : ∀ mt ∈ ms, mt.Valid) (hf : Fits ms gs) :
    let bs := bytes ms gs
    let b : ByteArray := ⟨bs.toArray⟩
    encodeModule? (core ms gs) = .ok bs ∧ Decode.decodeModule b = .ok (core ms gs) ∧
    ∃ s p, Convert.decompileBytes b = .ok (ast ms gs) ∧
      Render.render (ast ms gs) = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok (core ms gs) ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs ∧ canonical? b = some bs := by
  intro bs b
  have hw := (encode_iff ms gs hv bs).mpr ⟨hf, rfl⟩
  have he : Encodes b.data.toList (core ms gs) := by
    simpa [b] using encodeModule?_sound hw
  obtain ⟨s, p, hd, hs, hp, _, hc, hk⟩ := grammar ms gs hv b he
  have hb := (hk bs).2.mpr ⟨hf, rfl⟩
  exact ⟨hw, Decode.decodeModule_complete he (by simp [core]), s, p, hd, hs, hp, hc,
    (hk bs).1.mpr hb, hb⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
