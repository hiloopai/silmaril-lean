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

/-- Nested modules may use a lexical source occurrence directly. The
shared allocation check excludes indexed groups with the same name. -/
theorem Exported.ofDeclared {p : Prepared} {w : Elaboration.World} {g : Schema} {ds}
    (src : Declared p w g.header.modulePath ds)
    (names : (Datatype.Source.inductives ds).map (·.name.val) = g.header.names) (same : UniqueAt p g) :
    Exported w g :=
  (src.regular names same).elim fun h ops => ⟨h, ops⟩

/-- Recognize top-level variants and simultaneous groups. Aliases in a
simultaneous group contribute no inductive member. -/
def declares (g : Schema) (f : Surface.File) : Bool :=
  (Elaboration.moduleName f).any (fun m => g.header.modulePath == [m]) &&
    f.decls.any (fun d => match d.val with
      | .types [⟨x, _, _, .variant _⟩] => g.header.names == [x.val]
      | .types (x :: y :: ds) => g.header.names == (Datatype.Source.inductives (x :: y :: ds)).map (·.name.val)
      | _ => false)

/-- A matching name must determine the complete layout, including tag
order, parameter kinds, fields and the surrounding nominal environment. -/
def Unique (p : Prepared) (g : Schema) : Prop := UniqueAt p g

instance (p : Prepared) (g : Schema) : Decidable (Unique p g) :=
  letI : DecidableEq Schema := Library.Structural.Source.layoutEq
  inferInstanceAs (Decidable (UniqueAt p g))

end Silmaril.Logic.Lem.ToIsabelle.Variant
