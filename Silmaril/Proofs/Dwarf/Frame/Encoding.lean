module

public import Silmaril.Dwarf.Frame.Encoding.Defs
import Silmaril.Dwarf.Frame.Decoder.Thms
import Silmaril.Proofs.Dwarf.Frame.Header
import Silmaril.Proofs.Dwarf.Frame.Opcodes

public section
namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame

theorem common_encoding (e : Wire.Endian) (legacy : Option Width) (item : Decode.Entry)
    (cie : Cie) : Decode.CommonBytes e legacy item cie ↔
      Encoding.CommonBody e legacy item cie ∧ ∃ rules, cie.initialize = .ok rules := by
  simp only [Decode.CommonBytes, Encoding.CommonBody, Header.header_iff, Opcodes.program_iff,
    ← and_assoc, exists_and_right]

theorem frame_encoding (e : Wire.Endian) (item : Decode.Entry) (f : Fde) :
    Decode.FrameBytes e item f ↔ Encoding.FrameBody e item f := by
  simp only [Decode.FrameBytes, Encoding.FrameBody, Opcodes.program_iff]

theorem origins (e : Wire.Endian) (legacy : Option Width) (bs : ByteArray)
    (s : DebugFrame) (h : decodeFrame e bs legacy = .ok s) : Encoding.Origins e legacy bs s := by
  obtain ⟨items, spans, cies, fdes⟩ := decodeFrame_programOrigins _ _ _ h
  have common : ∀ p ∈ s.cies, ∃ i ∈ items, i.start = p.1 ∧ i.ciePointer = none ∧
      Encoding.CommonBody e legacy i p.2 := by
    intro p hp
    obtain ⟨i, hi, key, id, body⟩ := cies p hp
    exact ⟨i, hi, key, id, ((common_encoding ..).mp body).1⟩
  refine ⟨items, spans, common, ?_⟩
  intro d hd
  obtain ⟨i, hi, key, ptr, body⟩ := fdes d hd
  have link := (decodeFrame_linked _ _ _ h d hd).1
  have hc : (d.cieOffset, d.fde.cie) ∈ s.cies.filter (fun p => p.1 == d.cieOffset) := by
    simp [link]
  exact ⟨⟨i, hi, key, ptr, (frame_encoding ..).mp body⟩, common _ (List.mem_filter.mp hc).1⟩

end Silmaril.Proofs.Dwarf.Frame
