module

public import Silmaril.Languages.Rust.CellLowering.Lower
public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Defs
public import Silmaril.Languages.Rust.Token.Group
public import Silmaril.Languages.Rust.Token.Lex
import Silmaril.Proofs.Languages.Rust.CellLowering.SelectedCall

public section

namespace Silmaril.Languages.Rust.CellLowering

open Grammar Silmaril.Semantics.Rust

/-- `lowerCall` succeeds with exactly the calls admitted by `Call`. In particular,
`Call`'s typed action already implies the executable arity check. -/
theorem lowerCall_eq_ok_iff {linkage : Linkage} {locals : Locals} {expr : Expr} {call : LocatedCall} :
    (lowerCall linkage locals expr).map Subtype.val = .ok call ↔ Call linkage locals expr call :=
  Proofs.Languages.Rust.CellLowering.SelectedCall.lowerCall_eq_ok_iff

/-- On the existing overlap, a selected ordinary bare call keeps its exact
AST and siblings in both parser modes and lowers to the specified located action.
Lexing/grouping and the independent selected derivation are explicit premises. -/
theorem selectedBareCall_lower {source : String} {stream : TokenStream} {fuel : Nat}
    {rest : List TokenTree} {span : Span} {name : Ident} {operands : List Expr}
    {linkage : Linkage} {locals : Locals} {binding : Binding} {args : List Value}
    {action : RustBelt.Action}
    (grouped : (lex source).bind group = .ok stream)
    (selected : SelectedExprPrefix stream.eofByte fuel stream.trees
      (.operand (.call span (.path name.span name []) operands)) rest)
    (resolved : linkage.resolve locals name = .ok binding)
    (evaluated : operands.mapM (readOperand locals) = .ok args)
    (typed : binding.primitive.action args = some action) :
    let expr := Expr.call span (.path name.span name []) operands
    (do let input ← (lex source).bind group
        Parser.expressionPrefix .ranges fuel input.eofByte input.trees) = .ok (.operand expr, rest) ∧
    Parser.expressionPrefix .legacy fuel stream.eofByte stream.trees = .ok (expr, rest) ∧
    (lowerCall linkage locals expr).map Subtype.val = .ok ⟨span, binding, args, action⟩ :=
  Proofs.Languages.Rust.CellLowering.SelectedCall.selectedBareCall_lower grouped selected resolved evaluated typed

end Silmaril.Languages.Rust.CellLowering
