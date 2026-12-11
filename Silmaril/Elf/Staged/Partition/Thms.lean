module

public import Silmaril.Elf.Staged.Partition.Defs
public import Silmaril.Formats.ELF.Category.Thms
import Silmaril.Proofs.Elf.Staged.Partition

@[expose] public section

namespace Silmaril.Elf.Staged.Partition
open Formats

/-- Serializing the retained ELF tree recovers the original file. -/
theorem decode_lossless {bytes : Bytes} {ast : LayoutAst}
    (h : PartitionedParser.checked decode bytes = some ast) :
    Bytes.ofList ast.1.tree.bytes = bytes :=
  PartitionedParser.ofDecoder_lossless decode rootTag h

theorem regions_bounded {bytes : Bytes} {ast : LayoutAst}
    (h : PartitionedParser.checked decode bytes = some ast) : ∀ region ∈ regions ast,
    region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length :=
  Proofs.Elf.Staged.Partition.regions_bounded h

/-- The staged reader's section overlays and byte-tree serializer have the same
success relation as the ELF tree exported by the CLI. -/
def losslessElfLike : LosslessElfLike :=
  LosslessElfLike.ofPartitionDecoder decode rootTag (·.2.1.header) regions regions_bounded

end Silmaril.Elf.Staged.Partition
