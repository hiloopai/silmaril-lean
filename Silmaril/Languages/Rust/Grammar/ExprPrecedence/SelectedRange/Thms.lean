module

public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Each independent derivation is realized by the selected production prefix. -/
theorem expressionPrefix_ranges_of_derivation {fuel eofByte : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eofByte fuel trees expr rest) :
    Parser.expressionPrefix .ranges fuel eofByte trees = .ok (expr, rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_of_derivation derives

/-- Compose the complete marked receiver, a chain of plain methods, and
the exact outer siblings. The receiver and each argument group use their
own closing byte and the shared decremented expression fuel. -/
theorem expressionPrefix_ranges_paren_method_chain_of_child {fuel eofByte count : Nat}
    {opening closing : Span} {children afterParen rest : List TokenTree}
    {inner : RangeEnabledExpr} {receiver : SelectedRangeGroup}
    (marked : ParenRangeDot children)
    (child : SelectedExprPrefix closing.startByte fuel children inner [])
    (suffixChain : SelectedParenMethodsPrefix fuel fuel
      (.paren opening closing inner) afterParen receiver rest count)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    Parser.expressionPrefix .ranges (fuel + 1) eofByte (.group .paren opening closing children :: afterParen) =
      .ok (.group receiver, rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_paren_method_chain_of_child
    marked child suffixChain noDot noAssign

/-- The original optional single-suffix rule when there is no further
plain method envelope at its returned suffix. -/
theorem expressionPrefix_ranges_paren_postfix_of_child {fuel eofByte : Nat}
    {opening closing : Span} {children afterParen rest : List TokenTree}
    {inner : RangeEnabledExpr} {receiver : SelectedRangeGroup}
    (marked : ParenRangeDot children)
    (child : SelectedExprPrefix closing.startByte fuel children inner [])
    (suffixStep : SelectedParenMethodPrefix fuel (.paren opening closing inner) afterParen receiver rest)
    (noMore : ¬ BeginsSelectedParenMethod rest)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    Parser.expressionPrefix .ranges (fuel + 1) eofByte (.group .paren opening closing children :: afterParen) =
      .ok (.group receiver, rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_paren_postfix_of_child
    marked child suffixStep noMore noDot noAssign

/-- At fixed argument fuel, a derivable chain needs exactly its number
of method suffixes in chain fuel. Its stopping test uses no chain step. -/
theorem selectedParenMethods_chainFuel_iff {argFuel oldFuel newFuel count : Nat}
    {receiver result : SelectedRangeGroup} {trees rest : List TokenTree}
    (derives : SelectedParenMethodsPrefix argFuel oldFuel receiver trees result rest count) :
    SelectedParenMethodsPrefix argFuel newFuel receiver trees result rest count ↔ count ≤ newFuel :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.selectedParenMethods_chainFuel_iff derives

/-- A marked parenthesis alone leaves its original siblings when the
suffix has no selected method, range or assignment. -/
theorem expressionPrefix_ranges_paren_of_child {fuel eofByte : Nat} {opening closing : Span}
    {children rest : List TokenTree} {inner : RangeEnabledExpr}
    (marked : ParenRangeDot children)
    (child : SelectedExprPrefix closing.startByte fuel children inner [])
    (noMethod : ¬ BeginsSelectedParenMethod rest)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    Parser.expressionPrefix .ranges (fuel + 1) eofByte (.group .paren opening closing children :: rest) =
      .ok (.group (.paren opening closing inner), rest) :=
  expressionPrefix_ranges_paren_method_chain_of_child marked child (.stop noMethod) noDot noAssign

/-- A selected call consumes the bare callee and its argument group. The
arguments run at the closing delimiter byte, and the caller retains all
outer siblings when there is no following range or assignment. -/
theorem expressionPrefix_ranges_call_of_arguments {fuel eofByte : Nat}
    {nameSpan opening closing : Span} {spelling : String} {callee : Ident}
    {children rest : List TokenTree} {args : List (RangeEnabledExpr × Option Span)}
    (name : FnTypeParamIdent nameSpan spelling callee) (marked : ParenRangeDot children)
    (arguments : SelectedCallArguments closing.startByte fuel fuel children args)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    Parser.expressionPrefix .ranges (fuel + 1) eofByte
      (.leaf nameSpan (.word spelling) :: .group .paren opening closing children :: rest) =
      .ok (.group (.call callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd)), rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_call_of_arguments
    name marked arguments noDot noAssign

/-- The scoped trait-qualified callee and its complete marked argument list
form a selected call. If no range or assignment follows, the original outer
siblings are returned. -/
theorem expressionPrefix_ranges_qualified_call_of_arguments {fuel eofByte : Nat}
    {trees children rest : List TokenTree} {callee : QualifiedPath Ty} {opening closing : Span}
    {args : List (RangeEnabledExpr × Option Span)}
    (head : SelectedQualifiedCallHead fuel trees callee opening closing children rest)
    (arguments : SelectedCallArguments closing.startByte fuel fuel children args)
    (noDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
    Parser.expressionPrefix .ranges (fuel + 1) eofByte trees =
      .ok (.group (.qualifiedCall callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd)), rest) :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_qualified_call_of_arguments
    head arguments noDot noAssign

/-- With the expression fuel fixed, a derivable argument list needs exactly
one more list fuel step than its written comma count. A trailing comma
requires the final empty-list step. -/
theorem selectedCallArguments_listFuel_iff {eofByte exprFuel oldFuel newFuel : Nat}
    {trees : List TokenTree} {args : List (RangeEnabledExpr × Option Span)}
    (derives : SelectedCallArguments eofByte exprFuel oldFuel trees args) :
    SelectedCallArguments eofByte exprFuel newFuel trees args ↔
      (args.filterMap Prod.snd).length < newFuel :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.selectedCallArguments_listFuel_iff derives

/-- For derivable inputs, the scoped grammar and the selected production
prefix agree on the AST and the exact sibling suffix. -/
theorem expressionPrefix_ranges_iff {fuel eofByte : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (scope : SelectedExprInput fuel eofByte trees) :
    Parser.expressionPrefix .ranges fuel eofByte trees = .ok (expr, rest) ↔
      SelectedExprPrefix eofByte fuel trees expr rest :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionPrefix_ranges_iff scope

/-- The selected complete entry checks EOF after the same scoped prefix. -/
theorem expressionWith_ranges_of_derivation {eofByte : Nat} {trees rest : List TokenTree}
    {expr : RangeEnabledExpr} (derives : SelectedExprPrefix eofByte (8 * eofByte + 16) trees expr rest) :
    Parser.expressionWith .ranges eofByte trees = match rest with
      | [] => .ok expr
      | first :: _ => .error ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩ :=
  Proofs.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.expressionWith_ranges_of_derivation derives

end Silmaril.Languages.Rust.Grammar
