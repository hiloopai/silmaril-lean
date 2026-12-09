module

public import Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Syntax.Generics

namespace Silmaril.Languages.Rust

public section

inductive GatMode where
  | declaration
  | assignment
  deriving Repr, DecidableEq

inductive GatTail : GatMode → Type where
  | required (bounds : Option (BoundsClause GenericBound)) (clause : Option WhereClause) (semi : Span) :
      GatTail .declaration
  | assigned (equals : Span) (rhs : Ty) (clause : Option WhereClause) (semi : Span) :
      GatTail .assignment

structure GatTypeItem (mode : GatMode) where
  keyword : Span
  name : Ident
  params : GenericParams
  tail : GatTail mode

inductive GatMember (mode : GatMode) where
  | ordinary (item : AssociatedItem)
  | gat (item : GatTypeItem mode)

structure GatBody (mode : GatMode) where
  opening : Span
  closing : Span
  innerAttrs : List Attribute
  members : List (Decorated (GatMember mode))

structure GatTraitHead where
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause

/-- A positive head, without the impl reader's reparse start slices. -/
structure GatImplHead where
  generics : Option GenericParams
  traitRef : ImplTrait
  selfTy : Ty
  whereClause : Option WhereClause

inductive GatItem where
  | traitItem (keyword : Span) (head : GatTraitHead) (body : GatBody .declaration)
  | implItem (keyword : Span) (head : GatImplHead) (body : GatBody .assignment)

end
end Silmaril.Languages.Rust
