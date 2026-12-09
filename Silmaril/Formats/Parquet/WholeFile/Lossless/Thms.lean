module

public import Silmaril.Formats.Parquet.WholeFile.Lossless.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms
public import Silmaril.Semantics.Relational.LosslessBridge.Thms

/-! Soundness and conversion laws for the scoped Parquet reader adapter. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered

open Silmaril.Formats
open Silmaril.Relational
open Silmaril.Formats.Compression

/-- A successful canonical reader result is admitted by the ordered wire relation. -/
theorem canonicalRelation_sound {bytes : Bytes} {table : Scan.Observation String Value}
    (read : canonicalRelation bytes table) : valid bytes table := by
  exact readFile_valid read

/-- The canonical adapter has at most one table for each structured byte string. -/
theorem canonicalRelation_lawful : FormatRelation.Lawful canonicalRelation := by
  intro bytes table table' left right
  simpa [canonicalRelation] using left.symm.trans right

/-- The canonical adapter is exactly the generic fixed-byte bridge. -/
theorem canonicalLossless_format :
    FormatRelation.ofLossless canonicalLossless = canonicalRelation := by
  exact FormatRelation.ofLossless_toLossless canonicalRelation canonicalRelation_lawful

/-- A list-byte decode in the canonical adapter is the reader on its exact
structured-byte image. -/
theorem canonicalLossless_decode_iff {stored : List UInt8}
    {table : Scan.Observation String Value} :
    canonicalLossless.rel stored table ↔ canonicalRelation (Bytes.ofList stored) table := by
  rfl

end Silmaril.Formats.Parquet.WholeFile.Ordered
