module

public import Silmaril.Languages.Rust.Source.Defs

/-! # Rust source identifiers, paths and types -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- An identifier occurrence. `text` excludes the optional `r#` prefix,
`raw` records its presence and `span` includes it. -/
structure Ident where
  span : Span
  text : String
  raw : Bool
  deriving DecidableEq, Repr

/-- An unresolved reference lifetime occurrence. `text` is verbatim after the
leading apostrophe, including any `r#` marker. `span` covers the full occurrence
including the apostrophe. -/
structure Lifetime where
  span : Span
  text : String
  deriving DecidableEq, Repr

/-- Source mutability. The immutable case denotes a shared reference in an
ordinary borrow or reference type, or the written `const` in a raw borrow
or raw pointer type. -/
inductive Mutability where
  | immutable
  | mutable
  deriving DecidableEq, Repr

/-- A written angle argument clause. `turbofish` records the preceding `::`
when present. `commas` contains all comma spans in order, including a trailing
comma when written. A segment can carry an explicit clause with zero arguments. -/
structure PathArguments (α : Type) where
  turbofish : Option Span
  openAngle : Span
  args : List α
  commas : List Span
  closeAngle : Span
  deriving Repr

/-- Source keywords that can occupy a segment of an expression or type path. -/
inductive PathKeyword where
  | crate
  | self
  | super
  | selfType
  deriving DecidableEq, Repr

/-- The name of a segment in a general source path. -/
inductive PathName where
  | ident (name : Ident)
  | keyword (span : Span) (keyword : PathKeyword)
  deriving DecidableEq, Repr

def PathName.span : PathName → Span
  | .ident name => name.span
  | .keyword span _ => span

/-- A named segment with its optional written generic clause. -/
structure PathSegment (α : Type) (Name : Type := Ident) where
  name : Name
  arguments : Option (PathArguments α)
  deriving Repr

/-- A following segment and the `::` connector immediately before it. -/
structure PathStep (α : Type) (Name : Type := Ident) where
  separator : Span
  segment : PathSegment α Name
  deriving Repr

/-- An unresolved path with at least two identifier segments in source order. -/
structure MultiSegmentPath (α : Type) where
  first : PathSegment α
  second : PathStep α
  rest : List (PathStep α)
  deriving Repr

/-- A path from its optional root through its final segment and arguments.
The source AST uses this carrier for rooted and keyword paths and for the
trait path in a qualification. -/
structure SourcePath (α : Type) where
  span : Span
  leadingColonColon : Option Span
  first : PathSegment α PathName
  rest : List (PathStep α PathName)
  deriving Repr

/-- A qualified path from `<` through its last segment. The optional clause
records the written `as` and trait path. The first step includes the required
`::` after `>`. -/
structure QualifiedPath (α : Type) where
  span : Span
  openAngle : Span
  selfTy : α
  asTrait : Option (Span × SourcePath α)
  closeAngle : Span
  first : PathStep α PathName
  rest : List (PathStep α PathName)
  deriving Repr

/-- An unresolved source type. A single identifier path retains its ordered
type arguments. A reference without a written lifetime carries `none`. -/
inductive Ty where
  | path (span : Span) (name : Ident) (args : List Ty)
  | unit (span : Span)
  | ref (span : Span) (lifetime : Option Lifetime) (mutability : Mutability) (pointee : Ty)
  | multiPath (span : Span) (path : MultiSegmentPath Ty)
  | sourcePath (path : SourcePath Ty)
  | qualifiedPath (path : QualifiedPath Ty)
  | paren (span openParen : Span) (inner : Ty) (closeParen : Span)
  /-- The elements and all written commas, including a trailing comma, are in source order.
  A parsed tuple has at least one element. The empty form uses `unit`. -/
  | tuple (span openParen : Span) (elements : List Ty) (commas : List Span) (closeParen : Span)
  | slice (span openBracket : Span) (element : Ty) (closeBracket : Span)
  /-- The length spelling is the verbatim unsuffixed decimal token, including any underscores. -/
  | array (span openBracket : Span) (element : Ty) (semiSpan lengthSpan : Span) (length : String)
      (closeBracket : Span)
  | rawPtr (span starSpan qualifierSpan : Span) (mutability : Mutability) (pointee : Ty)
  deriving Repr

/-- The source range of the type occurrence. -/
def Ty.span : Ty → Span
  | .path span .. | .unit span | .ref span .. | .multiPath span .. => span
  | .sourcePath source => source.span
  | .qualifiedPath qualified => qualified.span
  | .paren span .. | .tuple span .. | .slice span .. | .array span .. | .rawPtr span .. => span

end Silmaril.Languages.Rust
