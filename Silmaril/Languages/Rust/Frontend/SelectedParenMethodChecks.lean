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

#print axioms expressionPrefix_ranges_paren_postfix_of_child
#print axioms expressionPrefix_ranges_paren_of_child
#print axioms expressionPrefix_ranges_iff

private def p (byte : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨byte, byte + 1⟩ (.punct ch spacing)

private def name (byte : Nat) (text : String) : Ident :=
  ⟨⟨byte, byte + 1⟩, text, false⟩

private def fromSource (fuel : Nat) (source : String) : Except Diagnostic (RangeEnabledExpr × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.expressionPrefix .ranges fuel stream.eofByte stream.trees

private def childTrees : List TokenTree := [p 1 '.' .joint, p 2 '.']
private def inner : RangeEnabledExpr :=
  .range ⟨none, ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩, none⟩
private def receiver : SelectedRangeGroup := .paren ⟨0, 1⟩ ⟨3, 4⟩ inner
private def result : SelectedRangeGroup :=
  .methodCall receiver ⟨4, 5⟩ .alone (name 5 "m") ⟨6, 7⟩ ⟨7, 8⟩ [] []
private def methodTrees : List TokenTree :=
  [p 4 '.', .leaf ⟨5, 6⟩ (.word "m"), .group .paren ⟨6, 7⟩ ⟨7, 8⟩ []]
private def tail : List TokenTree := [p 8 ';', .leaf ⟨10, 14⟩ (.word "next")]

private theorem marked : ParenRangeDot childTrees :=
  .here ⟨_, [], .dotDot (by intro h; cases h), .inl rfl⟩

private theorem child : SelectedExprPrefix 3 1 childTrees inner [] :=
  .range .omitted (.exclusive (by intro h; cases h)) (.omitted rfl .eof)

private theorem methodStep (suffix : List TokenTree) :
    SelectedParenMethodPrefix 1 receiver (methodTrees ++ suffix) result suffix :=
  .method (.plain rfl (by decide) (by decide) rfl) .empty

example : Parser.expressionPrefix .ranges 2 14
      (.group .paren ⟨0, 1⟩ ⟨3, 4⟩ childTrees :: (methodTrees ++ tail)) =
    .ok (.group result, tail) :=
  expressionPrefix_ranges_paren_postfix_of_child marked child (methodStep tail) (by intro h; cases h)
    (by rintro ⟨_, _, written, _⟩; cases written)
    (by rintro ⟨_, written⟩; cases written)

private def outerOperatorTrees : List TokenTree := [p 8 '.' .joint, p 9 '.']
private def outerOperator : RangeOperator := ⟨.exclusive, ⟨8, 9⟩, ⟨9, 10⟩, none, .alone⟩
private def endpointInput : List TokenTree :=
  .group .paren ⟨0, 1⟩ ⟨3, 4⟩ childTrees :: (methodTrees ++ outerOperatorTrees)

private theorem endpoint :
    SelectedExprPrefix 10 2 endpointInput (.rangeWithGroup (some (.inr result)) outerOperator none) [] :=
  .range (.written (by rintro ⟨_, _, written, _⟩; cases written)
      (.paren marked child (.next (.plain rfl (by decide) (by decide) rfl) .empty
        (.stop (by intro h; cases h)))))
    (.exclusive (by intro h; cases h)) (.omitted rfl .eof)

example : Parser.expressionPrefix .ranges 2 10 endpointInput =
    .ok (.rangeWithGroup (some (.inr result)) outerOperator none, []) :=
  (expressionPrefix_ranges_iff ⟨_, _, endpoint⟩).mpr endpoint

example : fromSource 2 "(..).m(); next" = .ok (.group result, tail) := by cbv
example : fromSource 2 "(..).m().n" = .ok (.group result, [p 8 '.', .leaf ⟨9, 10⟩ (.word "n")]) := by cbv
example : fromSource 2 "(..).m(){}" = .ok (.group result, [.group .brace ⟨8, 9⟩ ⟨9, 10⟩ []]) := by cbv
example : fromSource 1 "(..).m()" =
    .error ⟨.parse, .unsupported, ⟨1, 2⟩, none, "parser recursion budget exhausted"⟩ := by cbv
example : fromSource 2 "(..).m(..,)" =
    .error ⟨.parse, .unsupported, ⟨10, 10⟩, none, "parser recursion budget exhausted"⟩ := by cbv
example : fromSource 3 "(..).m(..,)" =
    .ok (.group (.methodCall receiver ⟨4, 5⟩ .alone (name 5 "m") ⟨6, 7⟩ ⟨10, 11⟩
      [.range ⟨none, ⟨.exclusive, ⟨7, 8⟩, ⟨8, 9⟩, none, .joint⟩, none⟩] [⟨9, 10⟩]), []) := by cbv

example : parseExprWith .ranges "(1..2).m(..,(3..4),)..=5" =
    .ok (.rangeWithGroup
      (some (.inr (.methodCall
        (.paren ⟨0, 1⟩ ⟨5, 6⟩ (.range
          ⟨some (.natLit ⟨1, 2⟩ "1"), ⟨.exclusive, ⟨2, 3⟩, ⟨3, 4⟩, none, .alone⟩,
            some (.natLit ⟨4, 5⟩ "2")⟩))
        ⟨6, 7⟩ .alone (name 7 "m") ⟨8, 9⟩ ⟨19, 20⟩
        [.range ⟨none, ⟨.exclusive, ⟨9, 10⟩, ⟨10, 11⟩, none, .joint⟩, none⟩,
          .group (.paren ⟨12, 13⟩ ⟨17, 18⟩ (.range
            ⟨some (.natLit ⟨13, 14⟩ "3"), ⟨.exclusive, ⟨14, 15⟩, ⟨15, 16⟩, none, .alone⟩,
              some (.natLit ⟨16, 17⟩ "4")⟩))]
        [⟨11, 12⟩, ⟨18, 19⟩])))
      ⟨.inclusive, ⟨20, 21⟩, ⟨22, 23⟩, some ⟨21, 22⟩, .alone⟩
      (some (.inl (.natLit ⟨23, 24⟩ "5")))) := by cbv

private def failure (source : String) (selection : ExprSelection := .ranges) : Option (ErrorCode × Span × String) :=
  match parseExprWith selection source with
  | .ok _ => none
  | .error err => some (err.code, err.span, err.message)

example : failure "(1..2).m()" .legacy = some (.trailingInput, ⟨2, 3⟩, "trailing input") := by cbv
example : failure "(1..2).m(1..=)" = some (.expected, ⟨13, 13⟩, "expected an inclusive range end") := by cbv
example : failure "(1..2).m(...)" =
    some (.unsupported, ⟨9, 12⟩, "ellipsis is outside the range expression grammar") := by cbv
example : failure "(1..2).m(1..2..3)" =
    some (.unsupported, ⟨13, 15⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "(1..2).m(0 1..2)" = some (.expected, ⟨11, 12⟩, "expected ,") := by cbv
example : failure "(1..2).m(,)" = some (.expected, ⟨9, 10⟩, "expected expression") := by cbv
example : failure "(1..2).type()" = some (.expected, ⟨7, 11⟩, "expected identifier") := by cbv
example : failure "(1..2).m(]" = some (.mismatchedClose, ⟨9, 10⟩, "mismatched closing delimiter") := by cbv
example : failure "(1..2).m[0]" = some (.trailingInput, ⟨6, 7⟩, "trailing input") := by cbv
example : failure "(1..2). .m()" = some (.trailingInput, ⟨6, 7⟩, "trailing input") := by cbv
example : failure "(1..2).m::<T>()" = some (.trailingInput, ⟨6, 7⟩, "trailing input") := by cbv
example : failure "f(1..2).m()" = some (.trailingInput, ⟨7, 8⟩, "trailing input") := by cbv
example : failure "<T as Tr>::f(1..2).m()" = some (.trailingInput, ⟨18, 19⟩, "trailing input") := by cbv

end Silmaril.Languages.Rust.Frontend
