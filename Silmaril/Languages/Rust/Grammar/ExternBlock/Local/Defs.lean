module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
public import Silmaril.Languages.Rust.Grammar.ItemSequence
public import Silmaril.Languages.Rust.Grammar.Parser

/-! # Extern item statements in grouped Rust blocks -/

namespace Silmaril.Languages.Rust.Grammar

/-- Local extern statements may have outer attributes before the `unsafe`
keyword. Their syntax and exact suffix are delegated to the item attribute
parser. Without a leading hash, the original input is used verbatim. -/
public inductive LocalExternDecoration (eofByte : Nat) :
    List TokenTree → List Attribute → List TokenTree → Prop where
  | bare {trees : List TokenTree}
      (noHash : ∀ hash spacing rest, trees ≠ .leaf hash (.punct '#' spacing) :: rest) :
      LocalExternDecoration eofByte trees [] trees
  | decorated {hash : Span} {spacing : Spacing} {trees input : List TokenTree}
      {attrs : List Attribute}
      (written : ItemSequence.parseOuterAttrs eofByte (.leaf hash (.punct '#' spacing) :: trees) =
        .ok (attrs, input)) :
      LocalExternDecoration eofByte (.leaf hash (.punct '#' spacing) :: trees) attrs input

/-- A block statement step spends one unit of the body budget. The same
extern derivation as at file scope determines the exact block and remainder.
The surrounding block owns any following semicolon or expression. -/
public inductive LocalExternStmtPrefix (eofByte : Nat) :
    Nat → List TokenTree → Stmt → List TokenTree → Prop where
  | externBlock {fuel : Nat} {trees input rest : List TokenTree} {attrs : List Attribute}
      {block : ExternBlock}
      (decoration : LocalExternDecoration eofByte trees attrs input)
      (written : ExternBlockPrefix productionForeignMemberGrammar input block rest) :
      LocalExternStmtPrefix eofByte (fuel + 1) trees (.externBlock attrs block) rest

end Silmaril.Languages.Rust.Grammar
