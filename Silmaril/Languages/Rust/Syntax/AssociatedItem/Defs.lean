module

public import Silmaril.Languages.Rust.Syntax.Items

@[expose] public section

namespace Silmaril.Languages.Rust

/-- Context controls admitted associated members and function bodies. -/
inductive AssociatedItemMode where
  | traitDecl
  | traitImpl
  | inherentImpl
  deriving Repr, DecidableEq, BEq

/-- A required associated type or its trait-impl definition. -/
inductive AssociatedTypeBody where
  | required (semiSpan : Span)
  | definition (eqSpan : Span) (ty : Ty) (semiSpan : Span)
  deriving Repr

structure AssociatedTypeItem where
  span : Span
  keywordSpan : Span
  name : Ident
  body : AssociatedTypeBody
  deriving Repr

/-- Required in a trait, or initialized by the bounded const item grammar. -/
inductive AssociatedConstBody where
  | required (semiSpan : Span)
  | initialized (eqSpan : Span) (value : Expr) (semiSpan : Span)

structure AssociatedConstItem where
  span : Span
  keywordSpan : Span
  name : Ident
  colonSpan : Span
  ty : Ty
  body : AssociatedConstBody

/-- This opt-in sum is separate from the legacy list of functions. -/
inductive AssociatedItem where
  | function (value : AssociatedFn)
  | typeItem (value : AssociatedTypeItem)
  | macroItem (value : MacroItem)
  | constItem (value : AssociatedConstItem)

structure OrderedAssociatedBody where
  openBrace : Span
  closeBrace : Span
  innerAttrs : List Attribute
  members : List (Decorated AssociatedItem)

/-- Keep body spans and attributes while projecting only functions in source order. -/
def OrderedAssociatedBody.functionsOnly (body : OrderedAssociatedBody) : AssociatedBody :=
  ⟨body.openBrace, body.closeBrace, body.innerAttrs, body.members.filterMap fun member =>
    match member.value with
    | .function f => some ⟨member.decoration, f⟩
    | .typeItem _ | .macroItem _ | .constItem _ => none⟩

/-- The existing trait/impl header carrier (with the function projection
in its body), paired with the complete ordered members. Only the opt-in
parser constructs this result; general item parsing still returns `Item`. -/
structure OrderedAssociatedItem where
  headerAndFunctions : Item
  members : List (Decorated AssociatedItem)

end Silmaril.Languages.Rust
