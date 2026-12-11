module

public import Silmaril.Logic.Lem.Standard.Variant.Imports

/-! # A simultaneous group with one parameter profile per member -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed

open Datatype Core Elaboration

structure Exported (w : World) (g : Datatype.Indexed.Schema) : Prop where
  layout : g.labels.Realizes w.types
  exports : ∀ i c x, (g.group.body i).constructorName c = some x → Adapter.Mixed.Exports w.frame layout i c x

/-- The path and ordered names identify the whole indexed allocation,
including the edge labels, and exclude regular namesakes. -/
abbrev Unique (P : Adapter.Prepared) (g : Datatype.Indexed.Schema) : Prop :=
  (∀ f ∈ P.indexed, f.schema.header.modulePath = g.header.modulePath →
    f.schema.header.names = g.header.names → f.schema = g) ∧
  (∀ f ∈ P.families, f.schema.header.modulePath = g.header.modulePath → f.schema.header.names ≠ g.header.names) ∧
  Adapter.NoNestedAt P g.header.modulePath g.header.names

variable {t ss} (d : Standard.Linked t ss) {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {L : Datatype.Indexed.Labels G heads} (h : L.Realizes d.development.world.types)

/-- A separate inclusion for the anonymous constructor and pattern operations. -/
def imports : @Pattern.Includes d.development.world.types _ _ d.development.world.runtime h.model :=
  includeThrough (basis d) (Adapter.indexedInclusion h)

def link : Hom L.fragment d.development.world.frag :=
  letI := d.development.world.types
  (imports d h).hom

end Silmaril.Logic.Lem.Standard.Variant.Indexed
