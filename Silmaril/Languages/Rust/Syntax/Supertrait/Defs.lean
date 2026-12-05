module

public import Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs

@[expose] public section

namespace Silmaril.Languages.Rust

/-- A selected trait with a written supertrait colon. The bound clause keeps
its spelling, including the distinction between an empty list and no colon.
This carrier is not a new case of legacy `Item`. -/
structure SupertraitItem where
  keyword : Span
  name : Ident
  generics : Option GenericParams
  supertraits : BoundsClause GenericBound
  whereClause : Option WhereClause
  body : OrderedAssociatedBody

/-- The written item span, excluding outer decoration. -/
def SupertraitItem.span (item : SupertraitItem) : Span :=
  ⟨item.keyword.startByte, item.body.closeBrace.endByte⟩

end Silmaril.Languages.Rust
