module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Defs

/-! # Recognizing a specified regular schema among all allocated groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter

/-- At this path and ordered list of members, every allocation has the
specified regular schema. Existence comes separately from the source
occurrence. Unrelated regular and indexed allocations are unrestricted. -/
abbrev UniqueAt (P : Prepared) (schema : Schema) : Prop :=
  (∀ f ∈ P.families, f.schema.header.modulePath = schema.header.modulePath →
    f.schema.header.names = schema.header.names → f.schema = schema) ∧
  (∀ f ∈ P.indexed, f.schema.header.modulePath = schema.header.modulePath →
    f.schema.header.names ≠ schema.header.names) ∧
  NoNestedAt P schema.header.modulePath schema.header.names

end Silmaril.Logic.Lem.Datatype.Adapter
