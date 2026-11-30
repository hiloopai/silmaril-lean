module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.SelectedRange
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust.Frontend

open Grammar

#print axioms expressionPrefix_ranges_qualified_call_of_arguments
#print axioms expressionPrefix_ranges_iff

private def punct (byte : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨byte, byte + 1⟩ (.punct ch spacing)

private def headTokens : List TokenTree :=
  [punct 0 '<', .leaf ⟨1, 2⟩ (.word "T"), .leaf ⟨3, 5⟩ (.word "as"),
    .leaf ⟨6, 8⟩ (.word "Tr"), punct 8 '>' .joint, punct 9 ':' .joint,
    punct 10 ':', .leaf ⟨11, 12⟩ (.word "f")]

private def callee : QualifiedPath Ty :=
  ⟨⟨0, 12⟩, ⟨0, 1⟩, .path ⟨1, 2⟩ ⟨⟨1, 2⟩, "T", false⟩ [],
    some (⟨3, 5⟩, ⟨⟨6, 8⟩, none, ⟨.ident ⟨⟨6, 8⟩, "Tr", false⟩, none⟩, []⟩),
    ⟨8, 9⟩, ⟨⟨9, 11⟩, ⟨.ident ⟨⟨11, 12⟩, "f", false⟩, none⟩⟩, []⟩

private def commaTail : List TokenTree := [punct 15 ',']
private def childTrees : List TokenTree := punct 13 '.' .joint :: punct 14 '.' .joint :: commaTail
private def outerSuffix : List TokenTree := [punct 17 ';', .leaf ⟨19, 23⟩ (.word "next")]
private def input : List TokenTree :=
  headTokens ++ (.group .paren ⟨12, 13⟩ ⟨16, 17⟩ childTrees :: outerSuffix)
private def arg : RangeEnabledExpr :=
  .range ⟨none, ⟨.exclusive, ⟨13, 14⟩, ⟨14, 15⟩, none, .joint⟩, none⟩
private def entries : List (RangeEnabledExpr × Option Span) := [(arg, some ⟨15, 16⟩)]
private def result : RangeEnabledExpr :=
  .group (.qualifiedCall callee ⟨12, 13⟩ ⟨16, 17⟩ [arg] [⟨15, 16⟩])

private theorem marked : ParenRangeDot childTrees :=
  .here ⟨_, commaTail, .dotDot (by intro h; cases h), .inl rfl⟩

private theorem head : SelectedQualifiedCallHead 2 input callee ⟨12, 13⟩ ⟨16, 17⟩ childTrees outerSuffix :=
  .asTrait (.plain rfl (by decide) (by decide) rfl)
    (.plain rfl (by decide) (by decide) rfl) (.plain rfl (by decide) (by decide) rfl) marked

private theorem arguments : SelectedCallArguments 16 2 2 childTrees entries :=
  .comma (.range .omitted (.exclusive (by intro h; cases h)) (.omitted rfl .comma)) .empty

example : Parser.expressionPrefix .ranges 3 23 input = .ok (result, outerSuffix) :=
  expressionPrefix_ranges_qualified_call_of_arguments (eofByte := 23) head arguments
    (by rintro ⟨_, _, written, _⟩; cases written) (by rintro ⟨_, written⟩; cases written)

private def fromSource (fuel : Nat) (source : String) : Except Diagnostic (RangeEnabledExpr × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.expressionPrefix .ranges fuel stream.eofByte stream.trees

example : fromSource 3 "<T as Tr>::f(..,); next" = .ok (result, outerSuffix) := by cbv
example : fromSource 2 "<T as Tr>::f(..,); next" =
    .error ⟨.parse, .unsupported, ⟨16, 16⟩, none, "parser recursion budget exhausted"⟩ := by cbv
example : fromSource 1 "<T as Tr>::f(..)" =
    .error ⟨.parse, .unsupported, ⟨1, 2⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : parseExprWith .ranges "<T as Tr>::f(1..2)..=4" =
    .ok (.rangeWithGroup (some (.inr (.qualifiedCall callee ⟨12, 13⟩ ⟨17, 18⟩
      [.range ⟨some (.natLit ⟨13, 14⟩ "1"), ⟨.exclusive, ⟨14, 15⟩, ⟨15, 16⟩, none, .alone⟩,
        some (.natLit ⟨16, 17⟩ "2")⟩] [])))
      ⟨.inclusive, ⟨18, 19⟩, ⟨20, 21⟩, some ⟨19, 20⟩, .alone⟩
      (some (.inl (.natLit ⟨21, 22⟩ "4")))) := by cbv

example : parseExprWith .ranges "<T as Tr>::f(1)" =
    .ok (.operand (.call ⟨0, 15⟩ (.qualifiedPath callee) [.natLit ⟨13, 14⟩ "1"])) := by cbv

private def failure (source : String) (selection : ExprSelection := .ranges) : Option (ErrorCode × Span × String) :=
  match parseExprWith selection source with
  | .ok _ => none
  | .error err => some (err.code, err.span, err.message)

example : failure "<T as Tr>::f(1..2)" .legacy = some (.expected, ⟨14, 15⟩, "expected ,") := by cbv
example : failure "<T as Tr>: :f(1..2)" = some (.expected, ⟨9, 10⟩, "expected ::") := by cbv
example : failure "<T as Tr>::(1..2)" = some (.expected, ⟨11, 17⟩, "expected identifier") := by cbv
example : failure "<T as Tr>::f(1..2,,)" = some (.expected, ⟨18, 19⟩, "expected expression") := by cbv
example : failure "<T as Tr>::f(1..=)" = some (.expected, ⟨17, 17⟩, "expected an inclusive range end") := by cbv
example : failure "<T as Tr>::f(1..2..3)" =
    some (.unsupported, ⟨17, 19⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "<T as Tr>::f(1...2)" =
    some (.unsupported, ⟨14, 17⟩, "ellipsis is outside the range expression grammar") := by cbv
example : failure "<Self as Tr>::f(..)" =
    some (.unsupported, ⟨0, 15⟩, "selected trait-qualified calls require identifier names") := by cbv
example : failure "<T>::f(1..2)" = some (.expected, ⟨8, 9⟩, "expected ,") := by cbv
example : failure "<T as Tr>::f[..]" = some (.trailingInput, ⟨12, 16⟩, "trailing input") := by cbv

end Silmaril.Languages.Rust.Frontend
