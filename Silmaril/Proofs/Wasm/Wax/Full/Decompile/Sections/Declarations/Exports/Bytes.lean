module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
import Silmaril.Wasm.Wax.Full.Decompile.ExportBounds.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Readback
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Source
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Encode

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe (encodeModule? encodeModule?_sound)

variable (ms : List Wasm.MemoryType) (slots : List Slot)

private theorem limit : WithinLocalsLimit (exportCore ms slots) := by
  simp [WithinLocalsLimit, exportCore, core]

public theorem exportReader (b : ByteArray) (he : Encodes b.data.toList (exportCore ms slots)) :
    Decode.decodeModule b = .ok (exportCore ms slots) ∧ slots.length ≤ 2^32 := by
  have hd := Decode.decodeModule_complete he (limit ms slots)
  refine ⟨hd, ?_⟩
  simpa [ExportOrder.ngi, exportCore, core] using (ExportBounds.decode_bounds hd).2.1

public theorem exportGrammar_iff (b : ByteArray) (he : Encodes b.data.toList (exportCore ms slots)) :
    (∃ d s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ RoundTrip.compileCore p = .ok (exportCore ms slots)) ↔
      (∀ mt ∈ ms, mt.Valid) ∧ (names slots).Nodup := by
  obtain ⟨hd, hcap⟩ := exportReader ms slots b he
  exact (RoundTrip.pipeline_iff_bytes (m' := exportCore ms slots) hd).symm.trans
    (exportPipeline_iff ms slots hcap)

public theorem exportGrammar (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (b : ByteArray) (he : Encodes b.data.toList (exportCore ms slots)) :
    let m := exportCore ms slots
    let d := exportAst ms slots
    Decode.decodeModule b = .ok m ∧
    ∃ s p, Convert.decompileBytes b = .ok d ∧ Render.render d = .ok s ∧
      parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧ relocModule Loc.dummy p = d ∧
      RoundTrip.compileCore p = .ok m ∧
      (RoundTrip.compileCore p >>= encodeModule?).toOption = canonical? b := by
  obtain ⟨hd, hcap⟩ := exportReader ms slots b he
  have hf := exportFields ms slots hv hn hcap
  obtain ⟨s, p, hs, hp, hr, _⟩ := Sections.source hf (exportReadable ms slots)
  have hc := exportCompile ms slots hv hn hcap p hr
  refine ⟨hd, s, p, Sections.decompileBytes_iff.mpr ⟨_, he, limit ms slots, hf⟩,
    hs, hp, hp, hr, hc, ?_⟩
  simp only [hc, canonical?, decode?_complete he (limit ms slots), Option.bind_some,
    bind, Except.bind]

public theorem exportCanonical_iff (hv : ∀ mt ∈ ms, mt.Valid) (b : ByteArray)
    (he : Encodes b.data.toList (exportCore ms slots)) (bs : List UInt8) :
    canonical? b = some bs ↔ ExportFits ms slots ∧ bs = exportBytes ms slots := by
  have hk : canonical? b = (encodeModule? (exportCore ms slots)).toOption := by
    rw [canonical?, decode?_complete he (limit ms slots)]; rfl
  rw [hk, toOption_eq_some_iff, exportEncode_iff ms slots hv]

public theorem exportFixpoint (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hf : ExportFits ms slots) :
    let m := exportCore ms slots
    let bs := exportBytes ms slots
    let b : ByteArray := ⟨bs.toArray⟩
    encodeModule? m = .ok bs ∧ Decode.decodeModule b = .ok m ∧
    ∃ s p, Convert.decompileBytes b = .ok (exportAst ms slots) ∧
      Render.render (exportAst ms slots) = .ok s ∧ parseString s = .ok p ∧
      RoundTrip.compileCore p = .ok m ∧ (RoundTrip.compileCore p >>= encodeModule?) = .ok bs ∧
      canonical? b = some bs := by
  intro m bs b
  have hw := (exportEncode_iff ms slots hv bs).mpr ⟨hf, rfl⟩
  have he : Encodes b.data.toList m := by simpa [b, m] using encodeModule?_sound hw
  obtain ⟨hd, s, p, hdcl, hs, hp, _, _, hc, hk⟩ := exportGrammar ms slots hv hn b he
  have hb := (exportCanonical_iff ms slots hv b he bs).mpr ⟨hf, rfl⟩
  exact ⟨hw, hd, s, p, hdcl, hs, hp, hc, toOption_eq_some_iff.mp (hk.trans hb), hb⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations
