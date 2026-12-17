module

public import Silmaril.Elf.RegionPartition.Defs
public import Silmaril.Prelude.Span.KBytes.Defs
import Silmaril.Proofs.Elf.RegionPartition.Placement

/-! # Region partitions of ELF bytes: placement

A content definition `c` holds bytes with no position. A placement fact says
where `c` sits in a source: `src.readSpanLE? ⟨off, c.len⟩ = some (c.read 0 c.len)`.
That is a single little-endian number comparison that the kernel decides. This
module turns the fact into the byte-list statement. Moving an unchanged
subtree reuses `c` and needs only a new placement fact.
-/

@[expose] public section

namespace Silmaril.Elf.RegionPartition

/-- A checked placement gives the content's bytes at that offset of the source. -/
theorem toList_of_placed {src c : KBytes} {off : Nat} (hs : src.wf = true) (hc : c.wf = true)
    (h : src.readSpanLE? ⟨off, c.len⟩ = some (c.read 0 c.len)) :
    (src.toList.drop off).take c.len = c.toList :=
  Proofs.Elf.RegionPartition.toList_of_placed hs hc h

/-- A checked placement fits inside the source. -/
theorem fits_of_placed {src c : KBytes} {off : Nat}
    (h : src.readSpanLE? ⟨off, c.len⟩ = some (c.read 0 c.len)) : off + c.len ≤ src.len :=
  Proofs.Elf.RegionPartition.fits_of_placed h

end Silmaril.Elf.RegionPartition
