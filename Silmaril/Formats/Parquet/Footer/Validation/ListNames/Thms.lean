module

public import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Validation.ListNames

/-! The list-name reference computes exactly the footer schema check. -/

public section

namespace Silmaril.Formats.Parquet.Footer.ListNames

/-- For every projection, depth bound and schema, the `HashSet` check and the
list reference agree. Rewriting with this lets `decide +kernel` run the
unmodified footer validation on concrete bytes. -/
theorem schemaLeavesWith_eq : @schemaLeavesWith = @schemaLeavesWithList :=
  Proofs.Formats.Parquet.Footer.ListNames.schemaLeavesWith_eq

end Silmaril.Formats.Parquet.Footer.ListNames
