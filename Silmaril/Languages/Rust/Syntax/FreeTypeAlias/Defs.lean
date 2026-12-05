module

public import Silmaril.Languages.Rust.Syntax.Type.Defs

@[expose] public section

namespace Silmaril.Languages.Rust

/-- A nongeneric free type alias. Decoration is stored by the enclosing item;
this is distinct from required and defined associated type members. -/
structure FreeTypeAlias where
  keywordSpan : Span
  name : Ident
  equalsSpan : Span
  rhs : Ty
  semiSpan : Span

/-- The written header, excluding decoration and `=`. -/
def FreeTypeAlias.headerSpan (item : FreeTypeAlias) : Span :=
  ⟨item.keywordSpan.startByte, item.name.span.endByte⟩

/-- The written alias from `type` through `;`. The body range is `rhs.span`. -/
def FreeTypeAlias.span (item : FreeTypeAlias) : Span :=
  ⟨item.keywordSpan.startByte, item.semiSpan.endByte⟩

end Silmaril.Languages.Rust
