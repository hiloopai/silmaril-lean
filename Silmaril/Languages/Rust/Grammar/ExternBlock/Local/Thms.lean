module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Local.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ExternBlock.Local

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A successful extern item statement is precisely an optionally decorated
extern derivation with one available body step and the exact original suffix. -/
theorem localExternStmtPrefix_iff {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} :
    Parser.localExternStmtPrefix fuel eofByte trees = .ok (some (stmt, rest)) ↔
      LocalExternStmtPrefix eofByte fuel trees stmt rest :=
  Proofs.Languages.Rust.Grammar.localExternStmtPrefix_iff

/-- The ordinary block parser prepends a derived local extern and continues
with one less body step at the same closing-brace EOF. The rest of the body
is delegated to that parser. Both brace and following sibling ranges survive. -/
theorem blockPrefixWithFuel_of_localExtern {fuel eofByte : Nat}
    {openSpan closeSpan : Span} {children rest suffix : List TokenTree} {stmt : Stmt}
    {stmts : List Stmt} {tail : Option Expr}
    (written : LocalExternStmtPrefix closeSpan.startByte (fuel + 1) children stmt rest)
    (continuation :
      Parser.blockPrefixWithFuel (fuel + 1) eofByte (.group .brace openSpan closeSpan rest :: suffix) =
        .ok (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ stmts tail, suffix)) :
    Parser.blockPrefixWithFuel (fuel + 2) eofByte (.group .brace openSpan closeSpan children :: suffix) =
      .ok (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ (stmt :: stmts) tail, suffix) :=
  Proofs.Languages.Rust.Grammar.blockPrefixWithFuel_of_localExtern written continuation

end Silmaril.Languages.Rust.Grammar
