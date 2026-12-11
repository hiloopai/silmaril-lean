module

public import Silmaril.Logic.Lem.Standard.Thms

/-! # A local datatype declaration and its final constructor symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant

open Datatype.Adapter

/-- The carrier and published operations come from the same group. -/
structure Exported (w : Elaboration.World) (g : Schema) : Prop where
  layout : g.group.Realizes w.types
  exports : ∀ i c x, (g.group.body i).constructorName c = some x → Exports w.frame layout i c x

/-- The native libraries use singleton, top-level variant declarations. -/
def declares (g : Schema) (f : Surface.File) : Bool :=
  (Elaboration.moduleName f).any (fun m => g.header.modulePath == [m]) &&
    f.decls.any (fun d => match d.val with
      | .types [⟨x, _, _, .variant _⟩] => g.header.names == [x.val]
      | _ => false)

/-- A matching name must determine the complete layout, including tag
order, parameter kinds, fields and the surrounding nominal environment. -/
def Unique (p : Prepared) (g : Schema) : Prop :=
  ∀ f ∈ p.families, f.schema.header.modulePath = g.header.modulePath →
    f.schema.header.names = g.header.names → f.schema = g

instance (p : Prepared) (g : Schema) : Decidable (Unique p g) :=
  letI : DecidableEq Schema := Library.Structural.Source.layoutEq
  inferInstanceAs (Decidable (∀ f ∈ p.families, f.schema.header.modulePath = g.header.modulePath →
    f.schema.header.names = g.header.names → f.schema = g))

end Silmaril.Logic.Lem.ToIsabelle.Variant
