module

public import Silmaril.Prelude.Span.KBytes.Defs
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Elf.RegionPartition

public theorem fits_of_placed {src c : KBytes} {off : Nat}
    (h : src.readSpanLE? ⟨off, c.len⟩ = some (c.read 0 c.len)) : off + c.len ≤ src.len := by
  unfold KBytes.readSpanLE? KBytes.readLE at h
  split at h
  · assumption
  · cases h

public theorem toList_of_placed {src c : KBytes} {off : Nat} (hs : src.wf = true)
    (hc : c.wf = true) (h : src.readSpanLE? ⟨off, c.len⟩ = some (c.read 0 c.len)) :
    (src.toList.drop off).take c.len = c.toList := by
  have fits := fits_of_placed h
  have read : src.read off c.len = c.read 0 c.len := by
    simpa [KBytes.readSpanLE?, KBytes.readLE, fits] using h
  rw [← KBytes.unpack_read src hs fits, read, KBytes.unpack_read c hc (Nat.le_of_eq (Nat.zero_add _)),
    List.drop_zero, List.take_of_length_le (Nat.le_of_eq (KBytes.length_toList c hc))]

end Silmaril.Proofs.Elf.RegionPartition
