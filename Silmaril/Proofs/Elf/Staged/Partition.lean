module

public import Silmaril.Elf.Staged.Partition.Defs
public import Silmaril.Formats.Category.Parser.Partition.Thms

@[expose] public section

namespace Silmaril.Proofs.Elf.Staged.Partition
open Silmaril.Formats Silmaril.Elf.Staged.Partition

theorem regions_bounded {bytes : Bytes} {ast : LayoutAst}
    (h : PartitionedParser.checked decode bytes = some ast) : ∀ region ∈ regions ast,
    region.span.start ≤ region.span.stop ∧ region.span.stop ≤ bytes.length := by
  intro region mem
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
  rw [← PartitionedParser.checked_width decode h]
  exact ⟨min_le_min (Nat.le_refl _) (Nat.le_max_left _ _), Nat.min_le_left _ _⟩

end Silmaril.Proofs.Elf.Staged.Partition
