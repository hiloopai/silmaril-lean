module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.Range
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

#print axioms expressionPrefix_ranges_of_derivation
#print axioms expressionPrefix_ranges_iff
#print axioms expressionPrefix_ranges_paren_of_child
#print axioms expressionPrefix_ranges_call_of_arguments
#print axioms selectedCallArguments_listFuel_iff
#print axioms expressionWith_ranges_of_derivation
#print axioms Parser.expressionPrefix_legacy
#print axioms Grammar.parseExprWith_legacy
#print axioms parseExprWith_legacy

private def fromSource (selection : ExprSelection) (fuel : Nat) (source : String) :
    Except Diagnostic (selection.Result × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.expressionPrefix selection fuel stream.eofByte stream.trees

private def punct (byte : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨byte, byte + 1⟩ (.punct ch spacing)

private def name (byte : Nat) (text : String) : Ident :=
  ⟨⟨byte, byte + 1⟩, text, false⟩

private def path (byte : Nat) (text : String) : Expr :=
  .path ⟨byte, byte + 1⟩ (name byte text) []

example : parseExprWith .ranges "r = &*p(1).m()..=&*q()" =
    .ok (.assign ⟨0, 22⟩ (path 0 "r") (.range
      ⟨some (.borrow ⟨4, 14⟩ .immutable (.deref ⟨5, 14⟩
          (.methodCall ⟨6, 14⟩ (.call ⟨6, 10⟩ (path 6 "p") [.natLit ⟨8, 9⟩ "1"])
            ⟨10, 11⟩ (name 11 "m") none ⟨12, 14⟩ []))),
        ⟨.inclusive, ⟨14, 15⟩, ⟨16, 17⟩, some ⟨15, 16⟩, .joint⟩,
        some (.borrow ⟨17, 22⟩ .immutable (.deref ⟨18, 22⟩ (.call ⟨19, 22⟩ (path 19 "q") [])))⟩)) :=
  by cbv

example : parseExprWith .ranges "a=b=..2" =
    .ok (.assign ⟨0, 7⟩ (path 0 "a") (.assign ⟨2, 7⟩ (path 2 "b") (.range
      ⟨none, ⟨.exclusive, ⟨4, 5⟩, ⟨5, 6⟩, none, .alone⟩, some (.natLit ⟨6, 7⟩ "2")⟩))) :=
  by cbv

example : parseExprWith .ranges "(x)..f(y)" =
    .ok (.range ⟨some (.paren ⟨0, 3⟩ (path 1 "x")), ⟨.exclusive, ⟨3, 4⟩, ⟨4, 5⟩, none, .alone⟩,
      some (.call ⟨5, 9⟩ (path 5 "f") [path 7 "y"])⟩) := by cbv

example : parseExprWith .ranges "x.." =
    .ok (.range ⟨some (path 0 "x"), ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩, none⟩) := by cbv

example : parseExprWith .ranges ".." =
    .ok (.range ⟨none, ⟨.exclusive, ⟨0, 1⟩, ⟨1, 2⟩, none, .alone⟩, none⟩) := by cbv

example : fromSource .ranges 4 "x..2; next" =
    .ok (.range ⟨some (path 0 "x"), ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩,
      some (.natLit ⟨3, 4⟩ "2")⟩, [punct 4 ';', .leaf ⟨6, 10⟩ (.word "next")]) := by cbv

example : fromSource .legacy 4 "x..2; next" =
    .ok (path 0 "x", [punct 1 '.' .joint, punct 2 '.', .leaf ⟨3, 4⟩ (.decimal "2"),
      punct 4 ';', .leaf ⟨6, 10⟩ (.word "next")]) := by cbv

example : parseRangeExpr "1..2" =
    .ok ⟨some (.natLit ⟨0, 1⟩ "1"), ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩,
      some (.natLit ⟨3, 4⟩ "2")⟩ := by cbv

private def afterRange : List TokenTree := [punct 7 ',']
private def afterOperator : List TokenTree := .leaf ⟨6, 7⟩ (.decimal "2") :: afterRange
private def dots : List TokenTree := punct 3 '.' .joint :: punct 4 '.' .joint :: punct 5 '=' :: afterOperator
private def afterEquals : List TokenTree := .leaf ⟨2, 3⟩ (.decimal "1") :: dots
private def beforeEquals : List TokenTree := punct 1 '=' :: afterEquals
private def input : List TokenTree := .leaf ⟨0, 1⟩ (.word "a") :: beforeEquals
private def rangeResult : RangeExpr :=
  ⟨some (.natLit ⟨2, 3⟩ "1"), ⟨.inclusive, ⟨3, 4⟩, ⟨5, 6⟩, some ⟨4, 5⟩, .alone⟩,
    some (.natLit ⟨6, 7⟩ "2")⟩

private theorem noDots {trees : List TokenTree} (h : parseCompoundPunctuationPrefix trees = none) :
    ¬ RangeDotPrefix trees := by
  rintro ⟨_, _, written, _⟩
  rw [parseCompoundPunctuationPrefix_iff.mpr written] at h
  contradiction

private theorem derivation :
    SelectedExprPrefix 8 4 input (.assign ⟨0, 7⟩ (path 0 "a") (.range rangeResult)) afterRange := by
  have dotsWritten : RangeOperatorPrefix dots rangeResult.operator afterOperator := .inclusive
  have notCallAtDots : ¬ StartsCall dots := by simp [StartsCall, dots, punct]
  have notMethodAtDots : ¬ StartsMethodDot dots := by
    rintro ⟨_, notJoint⟩
    exact notJoint ⟨⟨3, 4⟩, ⟨4, 5⟩, .joint, punct 5 '=' :: afterOperator, rfl⟩
  have tightLhs : ProductionTightExprPrefix 8 3 input (path 0 "a") beforeEquals :=
    .atomWithSuffix (by simp [StartsPunct, input]) (by simp [StartsPunct, input])
      (by cbv) (.stop (by simp [StartsCall, beforeEquals, punct])
        (by simp [StartsMethodDot, StartsPunct, beforeEquals, punct]))
  have tightStart : ProductionTightExprPrefix 8 2 afterEquals (.natLit ⟨2, 3⟩ "1") dots :=
    .atomWithSuffix (by simp [StartsPunct, afterEquals]) (by simp [StartsPunct, afterEquals])
      (by cbv) (.stop notCallAtDots notMethodAtDots)
  have tightStop : ProductionTightExprPrefix 8 2 afterOperator (.natLit ⟨6, 7⟩ "2") afterRange :=
    .atomWithSuffix (by simp [StartsPunct, afterOperator]) (by simp [StartsPunct, afterOperator])
      (by cbv) (.stop (by simp [StartsCall, afterRange, punct])
        (by simp [StartsMethodDot, StartsPunct, afterRange, punct]))
  have noEnd : ¬ RangeBoundary afterOperator := by
    change ¬ RangeBoundary (.leaf ⟨6, 7⟩ (.decimal "2") :: afterRange)
    intro h
    cases h
  have unmarkedInput : ¬ BeginsSelectedQualifiedRangeCall input := by intro h; cases h
  have unmarkedStart : ¬ BeginsSelectedQualifiedRangeCall afterEquals := by intro h; cases h
  have unmarkedStop : ¬ BeginsSelectedQualifiedRangeCall afterOperator := by intro h; cases h
  exact .assign (noDots rfl) (.legacy
    (by refine ⟨?_, ?_, unmarkedInput⟩ <;>
      simp [BeginsSelectedRangeGroup, BeginsSelectedRangeCall, input, beforeEquals, punct]) tightLhs)
    (noDots rfl) (.written (by simp [AssignmentBoundary]))
    (.range (.written (noDots rfl) (.legacy
      (by refine ⟨?_, ?_, unmarkedStart⟩ <;>
          simp [BeginsSelectedRangeGroup, BeginsSelectedRangeCall, afterEquals]) tightStart))
      dotsWritten
      (.written noEnd (noDots rfl) (.legacy
        (by refine ⟨?_, ?_, unmarkedStop⟩ <;>
          simp [BeginsSelectedRangeGroup, BeginsSelectedRangeCall, afterOperator, afterRange, punct])
        tightStop) .comma))

example : Parser.expressionPrefix .ranges 4 8 input =
    .ok (.assign ⟨0, 7⟩ (path 0 "a") (.range rangeResult), afterRange) :=
  (expressionPrefix_ranges_iff ⟨_, _, derivation⟩).mpr derivation

private def failure (source : String) (selection : ExprSelection := .ranges) : Option (ErrorCode × Span × String) :=
  match parseExprWith selection source with
  | .ok _ => none
  | .error err => some (err.code, err.span, err.message)

example : failure "x...=y" =
    some (.unsupported, ⟨1, 4⟩, "ellipsis is outside the range expression grammar") := by cbv
example : failure "x..y..=z" =
    some (.unsupported, ⟨4, 7⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "x..=..y" =
    some (.unsupported, ⟨4, 6⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "x..=" = some (.expected, ⟨4, 4⟩, "expected an inclusive range end") := by cbv
example : failure "x..=;" = some (.expected, ⟨4, 5⟩, "expected an inclusive range end") := by cbv
example : failure "x. .y" = some (.expected, ⟨3, 4⟩, "expected identifier") := by cbv
example : failure "x.. =y" = some (.expected, ⟨4, 5⟩, "expected expression") := by cbv
example : failure "x..=y = z" = some (.expected, ⟨6, 7⟩, "expected end of range expression") := by cbv
example : failure "x..2+3" = some (.expected, ⟨4, 5⟩, "expected end of range expression") := by cbv
example : failure "x..y;" = some (.trailingInput, ⟨4, 5⟩, "trailing input") := by cbv
example : failure "f(x..y)" .legacy = some (.expected, ⟨3, 4⟩, "expected ,") := by cbv
example : failure "(x..y)" .legacy = some (.trailingInput, ⟨2, 3⟩, "trailing input") := by cbv

example : fromSource .ranges 3 "x=1..2" =
    .error ⟨.parse, .unsupported, ⟨2, 3⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : parseExprWith .ranges "(1..2)..=(3..4)" =
    .ok (.rangeWithGroup
      (some (.inr (.paren ⟨0, 1⟩ ⟨5, 6⟩ (.range
        ⟨some (.natLit ⟨1, 2⟩ "1"), ⟨.exclusive, ⟨2, 3⟩, ⟨3, 4⟩, none, .alone⟩,
          some (.natLit ⟨4, 5⟩ "2")⟩))))
      ⟨.inclusive, ⟨6, 7⟩, ⟨8, 9⟩, some ⟨7, 8⟩, .alone⟩
      (some (.inr (.paren ⟨9, 10⟩ ⟨14, 15⟩ (.range
        ⟨some (.natLit ⟨10, 11⟩ "3"), ⟨.exclusive, ⟨11, 12⟩, ⟨12, 13⟩, none, .alone⟩,
          some (.natLit ⟨13, 14⟩ "4")⟩))))) := by cbv

example : parseExprWith .ranges "r=((1..2))" =
    .ok (.assign ⟨0, 10⟩ (path 0 "r") (.group (.paren ⟨2, 3⟩ ⟨9, 10⟩
      (.group (.paren ⟨3, 4⟩ ⟨8, 9⟩ (.range
        ⟨some (.natLit ⟨4, 5⟩ "1"), ⟨.exclusive, ⟨5, 6⟩, ⟨6, 7⟩, none, .alone⟩,
          some (.natLit ⟨7, 8⟩ "2")⟩)))))) := by cbv

example : parseExprWith .ranges "(x).f()..y" =
    .ok (.range ⟨some (.methodCall ⟨0, 7⟩ (.paren ⟨0, 3⟩ (path 1 "x"))
      ⟨3, 4⟩ (name 4 "f") none ⟨5, 7⟩ []), ⟨.exclusive, ⟨7, 8⟩, ⟨8, 9⟩, none, .alone⟩,
      some (path 9 "y")⟩) := by cbv

private def openRangeChild : List TokenTree := [punct 1 '.' .joint, punct 2 '.']
private def openRangeExpr : RangeEnabledExpr :=
  .range ⟨none, ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩, none⟩
private def outerSuffix : List TokenTree := [punct 4 ';', .leaf ⟨6, 10⟩ (.word "next")]

private theorem openRangeMarked : ParenRangeDot openRangeChild :=
  .here ⟨_, [], .dotDot (by intro h; cases h), .inl rfl⟩

private theorem openRangeInterior : SelectedExprPrefix 3 1 openRangeChild openRangeExpr [] :=
  .range .omitted (.exclusive (by intro h; cases h)) (.omitted rfl .eof)

example : Parser.expressionPrefix .ranges 2 10
      (.group .paren ⟨0, 1⟩ ⟨3, 4⟩ openRangeChild :: outerSuffix) =
    .ok (.group (.paren ⟨0, 1⟩ ⟨3, 4⟩ openRangeExpr), outerSuffix) :=
  expressionPrefix_ranges_paren_of_child openRangeMarked openRangeInterior (by intro h; cases h) (noDots rfl)
    (by rintro ⟨_, written⟩; cases written)

example : fromSource .ranges 2 "(..); next" =
    .ok (.group (.paren ⟨0, 1⟩ ⟨3, 4⟩ openRangeExpr), outerSuffix) := by cbv
example : fromSource .ranges 3 "((..))" =
    .ok (.group (.paren ⟨0, 1⟩ ⟨5, 6⟩
      (.group (.paren ⟨1, 2⟩ ⟨4, 5⟩ (.range
        ⟨none, ⟨.exclusive, ⟨2, 3⟩, ⟨3, 4⟩, none, .alone⟩, none⟩)))), []) := by cbv
example : fromSource .ranges 2 "((..))" =
    .error ⟨.parse, .unsupported, ⟨2, 3⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : failure "(1..=)..2" = some (.expected, ⟨5, 5⟩, "expected an inclusive range end") := by cbv
example : failure "x..(1..=)" = some (.expected, ⟨8, 8⟩, "expected an inclusive range end") := by cbv
example : failure "(1..2,3)" = some (.trailingInput, ⟨5, 6⟩, "trailing input") := by cbv
example : failure "(1...2)..3" =
    some (.unsupported, ⟨2, 5⟩, "ellipsis is outside the range expression grammar") := by cbv
example : failure "(1..2..3)" =
    some (.unsupported, ⟨5, 7⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "(1..2)..(3..4)..5" =
    some (.unsupported, ⟨14, 16⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "&(1..2)" = some (.trailingInput, ⟨3, 4⟩, "trailing input") := by cbv
example : failure "(1..2).start" = some (.trailingInput, ⟨6, 7⟩, "trailing input") := by cbv
example : failure "(1..2)..(3..4).start" =
    some (.expected, ⟨14, 15⟩, "expected end of range expression") := by cbv
example : failure "(1..2)=x" =
    some (.unsupported, ⟨6, 7⟩, "selected range group cannot be an assignment target") := by cbv
example : parseExprWith .ranges "(1..2" =
    .error ⟨.group, .unclosedGroup, ⟨5, 5⟩, some ⟨0, 1⟩, "unclosed delimiter"⟩ := by cbv

section SelectedCalls

example : parseExprWith .ranges "f(0,1..2,(..=3),g(),)" =
    .ok (.group (.call (name 0 "f") ⟨1, 2⟩ ⟨20, 21⟩
      [.operand (.natLit ⟨2, 3⟩ "0"),
        .range ⟨some (.natLit ⟨4, 5⟩ "1"), ⟨.exclusive, ⟨5, 6⟩, ⟨6, 7⟩, none, .alone⟩,
          some (.natLit ⟨7, 8⟩ "2")⟩,
        .group (.paren ⟨9, 10⟩ ⟨14, 15⟩ (.range
          ⟨none, ⟨.inclusive, ⟨10, 11⟩, ⟨12, 13⟩, some ⟨11, 12⟩, .alone⟩,
            some (.natLit ⟨13, 14⟩ "3")⟩)),
        .operand (.call ⟨16, 19⟩ (path 16 "g") [])]
      [⟨3, 4⟩, ⟨8, 9⟩, ⟨15, 16⟩, ⟨19, 20⟩])) := by cbv

example : parseExprWith .ranges "f(1..2)..=g(3..4)" =
    .ok (.rangeWithGroup
      (some (.inr (.call (name 0 "f") ⟨1, 2⟩ ⟨6, 7⟩
        [.range ⟨some (.natLit ⟨2, 3⟩ "1"), ⟨.exclusive, ⟨3, 4⟩, ⟨4, 5⟩, none, .alone⟩,
          some (.natLit ⟨5, 6⟩ "2")⟩] [])))
      ⟨.inclusive, ⟨7, 8⟩, ⟨9, 10⟩, some ⟨8, 9⟩, .alone⟩
      (some (.inr (.call (name 10 "g") ⟨11, 12⟩ ⟨16, 17⟩
        [.range ⟨some (.natLit ⟨12, 13⟩ "3"), ⟨.exclusive, ⟨13, 14⟩, ⟨14, 15⟩, none, .alone⟩,
          some (.natLit ⟨15, 16⟩ "4")⟩] [])))) := by cbv

example : parseExprWith .ranges "f(g(1..2))" =
    .ok (.group (.call (name 0 "f") ⟨1, 2⟩ ⟨9, 10⟩
      [.group (.call (name 2 "g") ⟨3, 4⟩ ⟨8, 9⟩
        [.range ⟨some (.natLit ⟨4, 5⟩ "1"), ⟨.exclusive, ⟨5, 6⟩, ⟨6, 7⟩, none, .alone⟩,
          some (.natLit ⟨7, 8⟩ "2")⟩] [])] [])) := by cbv

example : parseExprWith .ranges "f()" = .ok (.operand (.call ⟨0, 3⟩ (path 0 "f") [])) := by cbv

private def callComma : List TokenTree := [punct 4 ',']
private def callChildren : List TokenTree := punct 2 '.' .joint :: punct 3 '.' .joint :: callComma
private def callArg : RangeEnabledExpr :=
  .range ⟨none, ⟨.exclusive, ⟨2, 3⟩, ⟨3, 4⟩, none, .joint⟩, none⟩
private def callEntries : List (RangeEnabledExpr × Option Span) := [(callArg, some ⟨4, 5⟩)]
private def callSuffix : List TokenTree := [punct 6 ';', .leaf ⟨8, 12⟩ (.word "next")]
private def callResult : RangeEnabledExpr :=
  .group (.call (name 0 "f") ⟨1, 2⟩ ⟨5, 6⟩ [callArg] [⟨4, 5⟩])

private theorem callMarked : ParenRangeDot callChildren :=
  .here ⟨_, callComma, .dotDot (by intro h; cases h), .inl rfl⟩

private theorem callArguments : SelectedCallArguments 5 2 2 callChildren callEntries :=
  .comma (.range .omitted (.exclusive (by intro h; cases h)) (.omitted rfl .comma)) .empty

example : ¬ SelectedCallArguments 5 2 1 callChildren callEntries :=
  fun h => Nat.lt_irrefl 1 ((selectedCallArguments_listFuel_iff callArguments).mp h)

example : Parser.expressionPrefix .ranges 3 12
      (.leaf ⟨0, 1⟩ (.word "f") :: .group .paren ⟨1, 2⟩ ⟨5, 6⟩ callChildren :: callSuffix) =
    .ok (callResult, callSuffix) :=
  expressionPrefix_ranges_call_of_arguments (fuel := 2) (eofByte := 12) (nameSpan := ⟨0, 1⟩)
    (opening := ⟨1, 2⟩) (closing := ⟨5, 6⟩) (spelling := "f") (rest := callSuffix) (args := callEntries)
    (.plain rfl (by decide) (by decide) rfl) callMarked callArguments (noDots rfl) (by rintro ⟨_, written⟩; cases written)

example : fromSource .ranges 3 "f(..,); next" = .ok (callResult, callSuffix) := by cbv
example : fromSource .ranges 3 "f(..,..,)" =
    .error ⟨.parse, .unsupported, ⟨8, 8⟩, none, "parser recursion budget exhausted"⟩ := by cbv
example : fromSource .ranges 4 "f(..,..,)" =
    .ok (.group (.call (name 0 "f") ⟨1, 2⟩ ⟨8, 9⟩ [callArg,
      .range ⟨none, ⟨.exclusive, ⟨5, 6⟩, ⟨6, 7⟩, none, .joint⟩, none⟩] [⟨4, 5⟩, ⟨7, 8⟩]), []) := by cbv

example : failure "f(0 1..2)" = some (.expected, ⟨4, 5⟩, "expected ,") := by cbv
example : failure "f(1..2 g)" = some (.expected, ⟨7, 8⟩, "expected end of range expression") := by cbv
example : failure "f(,)" = some (.expected, ⟨2, 3⟩, "expected expression") := by cbv
example : failure "f(,1..2)" = some (.expected, ⟨2, 3⟩, "expected expression") := by cbv
example : failure "f(1..2,,)" = some (.expected, ⟨7, 8⟩, "expected expression") := by cbv
example : failure "f(..=)" = some (.expected, ⟨5, 5⟩, "expected an inclusive range end") := by cbv
example : failure "f(1..2..3)" =
    some (.unsupported, ⟨6, 8⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "f(1...2)" =
    some (.unsupported, ⟨3, 6⟩, "ellipsis is outside the range expression grammar") := by cbv
example : fromSource .ranges 4 "f[1..2]" =
    .ok (.operand (path 0 "f"), [.group .bracket ⟨1, 2⟩ ⟨6, 7⟩
      [.leaf ⟨2, 3⟩ (.decimal "1"), punct 3 '.' .joint, punct 4 '.', .leaf ⟨5, 6⟩ (.decimal "2")]]) := by cbv
example : failure "f[1..2]" = some (.trailingInput, ⟨1, 7⟩, "trailing input") := by cbv
example : parseExprWith .ranges "f(1..2]" =
    .error ⟨.group, .mismatchedClose, ⟨6, 7⟩, some ⟨1, 2⟩, "mismatched closing delimiter"⟩ := by cbv
example : failure "(f)(1..2)" = some (.expected, ⟨5, 6⟩, "expected ,") := by cbv
example : failure "f(1..2)()" = some (.trailingInput, ⟨7, 9⟩, "trailing input") := by cbv

end SelectedCalls

end Silmaril.Languages.Rust.Frontend
