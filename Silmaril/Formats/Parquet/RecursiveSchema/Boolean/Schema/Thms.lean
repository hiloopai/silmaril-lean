module

public import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Schema.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Schema.Thms

namespace Silmaril.Formats.Parquet.RecursiveSchema.Boolean

open RecursiveSchema (Entry RepetitionWire Unannotated)

public section

/-- The terminal plan refers to the original BOOLEAN SchemaElement and its
semantic annotation check, with the ancestor definition steps intact. -/
theorem PathWire.leaf_at {reader : ThriftCompact.Traversal.Reader} {original : Array Entry}
    {ctx : Repeated.Context} {path : Path} {plan : Plan} (wire : PathWire reader original ctx path plan) :
    ∃ entry, original[plan.site.location.ordinal]? = some entry ∧
      entry.1.physicalType = some .boolean ∧ RepetitionWire entry plan.site.nullable ∧ Unannotated entry :=
  Repeated.PlainLeaf.PathWire.leaf_at wire

end

end Silmaril.Formats.Parquet.RecursiveSchema.Boolean
