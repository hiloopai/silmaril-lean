module

public import Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Syntax.FreeTypeAlias.Defs

namespace Silmaril.Languages.Rust

/-- The selected item hierarchy. Modules own the full selected children; an
ordered trait or impl owns all members, not just its legacy function view. -/
public inductive GeneralizedItem where
  | ordinary (item : Item)
  | associated (item : OrderedAssociatedItem)
  | freeTypeAlias (item : FreeTypeAlias)
  | moduleItem (item : ModuleItem GeneralizedItem)

/-- A complete selected file, including leading inner attributes and source EOF. -/
public structure GeneralizedItemFile where
  span : Span
  innerAttrs : List Attribute
  items : List (Decorated GeneralizedItem)

end Silmaril.Languages.Rust
