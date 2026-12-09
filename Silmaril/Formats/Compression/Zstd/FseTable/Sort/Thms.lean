module

public import Silmaril.Formats.Compression.Zstd.FseTable.Sort.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Sort

public section

namespace Silmaril.Formats.Compression.Zstd.FseTable

/-- The structural order equals the merge-sort order. Compiled code runs the
merge sort. -/
@[csimp] theorem sortByState_eq_mergeSortByState : @sortByState = @mergeSortByState :=
  funext Proofs.Formats.Compression.Zstd.FseTable.Sort.sortByState_eq_mergeSortByState

end Silmaril.Formats.Compression.Zstd.FseTable
