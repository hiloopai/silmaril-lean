module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Schema.Defs

namespace Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf

open RecursiveSchema (Entry RepetitionWire Unannotated)

public section

/-- The terminal plan refers to the original physical SchemaElement and its
semantic annotation check, with the ancestor definition steps intact. -/
theorem PathWire.leaf_at {physical : Footer.PhysicalType} {reader : ThriftCompact.Traversal.Reader} {original : Array Entry}
    {ctx : Repeated.Context} {path : Path} {plan : Plan} (wire : PathWire physical reader original ctx path plan) :
    ∃ entry, original[plan.site.location.ordinal]? = some entry ∧
      entry.1.physicalType = some physical ∧ RepetitionWire entry plan.site.nullable ∧ Unannotated entry := by
  induction wire with
  | leaf found repetition annotation physicalType _ _ => exact ⟨_, found.1, physicalType, repetition, annotation⟩
  | group _ _ _ _ _ _ _ ih => exact ih
  | list _ _ _ _ _ _ _ _ ih => exact ih

end

end Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf
