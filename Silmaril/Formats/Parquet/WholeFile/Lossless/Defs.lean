module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs
public import Silmaril.Semantics.Relational.LosslessBridge.Defs

/-! A fixed-limit reader adapter for the ordered flat Parquet profile.

This relation is intentionally narrower than the independent Parquet wire
relations.  It records only successful executions of the existing reader at
canonical limits.  The bridge is useful to clients that need a lawful
`Lossless` carrier while the source-bound AST relation is developed separately.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered

open Silmaril.Formats
open Silmaril.Relational
open Silmaril.Formats.Compression

/-- The canonical, fixed-limit executable reader relation. -/
def canonicalRelation : FormatRelation (Scan.Observation String Value) :=
  fun bytes table => readFile {} bytes = .ok table

/-- Package the canonical reader relation as a lawful code over list bytes. -/
def canonicalLossless : Lossless (Scan.Observation String Value) :=
  FormatRelation.toLossless canonicalRelation (by
    intro bytes table table' left right
    simpa [canonicalRelation] using left.symm.trans right)

end Silmaril.Formats.Parquet.WholeFile.Ordered
