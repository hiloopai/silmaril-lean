module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.SelectedRange
import all Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust.Frontend

open Grammar

#print axioms expressionPrefix_ranges_paren_method_chain_of_child
#print axioms selectedParenMethods_chainFuel_iff
#print axioms expressionPrefix_ranges_iff

private def punct (byte : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨byte, byte + 1⟩ (.punct ch spacing)

private def ident (byte : Nat) (text : String) : Ident :=
  ⟨⟨byte, byte + 1⟩, text, false⟩

private def fromSource (fuel : Nat) (source : String) : Except Diagnostic (RangeEnabledExpr × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.expressionPrefix .ranges fuel stream.eofByte stream.trees

private def receiverTrees : List TokenTree := [punct 1 '.' .joint, punct 2 '.']
private def receiverExpr : RangeEnabledExpr :=
  .range ⟨none, ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩, none⟩
private def receiver : SelectedRangeGroup := .paren ⟨0, 1⟩ ⟨3, 4⟩ receiverExpr

private def argumentTrees : List TokenTree := [punct 11 '.' .joint, punct 12 '.' .joint, punct 13 ',']
private def argument : RangeEnabledExpr :=
  .range ⟨none, ⟨.exclusive, ⟨11, 12⟩, ⟨12, 13⟩, none, .joint⟩, none⟩

private def first : SelectedRangeGroup :=
  .methodCall receiver ⟨4, 5⟩ .alone (ident 5 "m") ⟨6, 7⟩ ⟨7, 8⟩ [] []
private def result : SelectedRangeGroup :=
  .methodCall first ⟨8, 9⟩ .alone (ident 9 "n") ⟨10, 11⟩ ⟨14, 15⟩ [argument] [⟨13, 14⟩]

private def suffixTrees (rest : List TokenTree) : List TokenTree :=
  punct 4 '.' :: .leaf ⟨5, 6⟩ (.word "m") :: .group .paren ⟨6, 7⟩ ⟨7, 8⟩ [] ::
    punct 8 '.' :: .leaf ⟨9, 10⟩ (.word "n") :: .group .paren ⟨10, 11⟩ ⟨14, 15⟩ argumentTrees :: rest
private def input (rest : List TokenTree) : List TokenTree :=
  .group .paren ⟨0, 1⟩ ⟨3, 4⟩ receiverTrees :: suffixTrees rest
private def semicolonTail : List TokenTree := [punct 15 ';', .leaf ⟨17, 21⟩ (.word "next")]

private theorem marked : ParenRangeDot receiverTrees :=
  .here ⟨_, [], .dotDot (by intro h; cases h), .inl rfl⟩
private theorem receiverChild : SelectedExprPrefix 3 2 receiverTrees receiverExpr [] :=
  .range .omitted (.exclusive (by intro h; cases h)) (.omitted rfl .eof)
private theorem argumentList : SelectedCallArguments 14 2 2 argumentTrees [(argument, some ⟨13, 14⟩)] :=
  .comma (.range .omitted (.exclusive (by intro h; cases h)) (.omitted rfl .comma)) .empty

private theorem chain {rest : List TokenTree} (stops : ¬ BeginsSelectedParenMethod rest) :
    SelectedParenMethodsPrefix 2 2 receiver (suffixTrees rest) result rest 2 :=
  .next (.plain rfl (by decide) (by decide) rfl) .empty
    (.next (.plain rfl (by decide) (by decide) rfl) argumentList (.stop stops))

example : Parser.expressionPrefix .ranges 3 21 (input semicolonTail) =
    .ok (.group result, semicolonTail) :=
  expressionPrefix_ranges_paren_method_chain_of_child marked receiverChild (chain (by intro h; cases h))
    (by rintro ⟨_, _, written, _⟩; cases written) (by rintro ⟨_, written⟩; cases written)

example : ¬ SelectedParenMethodsPrefix 2 1 receiver (suffixTrees semicolonTail) result semicolonTail 2 :=
  fun h => (by decide : ¬ 2 ≤ 1) <| (selectedParenMethods_chainFuel_iff (chain (by intro h; cases h))).mp h

private def operator : RangeOperator := ⟨.inclusive, ⟨15, 16⟩, ⟨17, 18⟩, some ⟨16, 17⟩, .alone⟩
private def endTree : List TokenTree := [.leaf ⟨18, 19⟩ (.decimal "5")]
private def rangeTail : List TokenTree := punct 15 '.' .joint :: punct 16 '.' .joint :: punct 17 '=' :: endTree
private def endpoint : RangeEnabledExpr :=
  .rangeWithGroup (some (.inr result)) operator (some (.inl (.natLit ⟨18, 19⟩ "5")))

private theorem endpointDerivation : SelectedExprPrefix 19 3 (input rangeTail) endpoint [] := by
  have tightEnd : ProductionTightExprPrefix 19 2 endTree (.natLit ⟨18, 19⟩ "5") [] :=
    .atomWithSuffix (by simp [StartsPunct, endTree]) (by simp [StartsPunct, endTree])
      (by cbv) (.stop (by simp [StartsCall]) (by simp [StartsMethodDot, StartsPunct]))
  have notBoundary : ¬ RangeBoundary endTree := by intro h; cases h
  have notDot : ¬ RangeDotPrefix endTree := by rintro ⟨_, _, written, _⟩; cases written
  exact .range (.written (by rintro ⟨_, _, written, _⟩; cases written)
      (.paren marked receiverChild (chain (by intro h; cases h))))
    .inclusive (.written notBoundary notDot
      (.legacy ⟨by simp [BeginsSelectedRangeGroup, endTree], by simp [BeginsSelectedRangeCall, endTree],
        by intro h; cases h⟩ tightEnd) .eof)

example : Parser.expressionPrefix .ranges 3 19 (input rangeTail) = .ok (endpoint, []) :=
  (expressionPrefix_ranges_iff ⟨_, _, endpointDerivation⟩).mpr endpointDerivation

example : fromSource 3 "(..).m().n(..,); next" = .ok (.group result, semicolonTail) := by cbv
example : parseExprWith .ranges "(..).m().n(..,)..=5" = .ok endpoint := by cbv
example : fromSource 2 "(..).m().n(..,); next" =
    .error ⟨.parse, .unsupported, ⟨8, 9⟩, none, "parser recursion budget exhausted"⟩ := by cbv
example : fromSource 3 "(..).m().n(..,).field" =
    .ok (.group result, [punct 15 '.', .leaf ⟨16, 21⟩ (.word "field")]) := by cbv

example : fromSource 4 "(..).m().n().p()" =
    .ok (.group (.methodCall
      (.methodCall first ⟨8, 9⟩ .alone (ident 9 "n") ⟨10, 11⟩ ⟨11, 12⟩ [] [])
      ⟨12, 13⟩ .alone (ident 13 "p") ⟨14, 15⟩ ⟨15, 16⟩ [] []), []) := by cbv

private def failure (source : String) : Option (ErrorCode × Span × String) :=
  match parseExprWith .ranges source with
  | .ok _ => none
  | .error diagnostic => some (diagnostic.code, diagnostic.span, diagnostic.message)

example : failure "(..).m().n(1..=)" = some (.expected, ⟨15, 15⟩, "expected an inclusive range end") := by cbv
example : failure "(..).m().n(,)" = some (.expected, ⟨11, 12⟩, "expected expression") := by cbv
example : failure "(..).m().n(...)" =
    some (.unsupported, ⟨11, 14⟩, "ellipsis is outside the range expression grammar") := by cbv
example : failure "(..).m().n(1..2..3)" =
    some (.unsupported, ⟨15, 17⟩, "chained range expressions are outside this expression profile") := by cbv
example : failure "(..).m().n::<T>()" = some (.trailingInput, ⟨8, 9⟩, "trailing input") := by cbv
example : failure "(..).m().n[0]" = some (.trailingInput, ⟨8, 9⟩, "trailing input") := by cbv
example : failure "(..).m().n(]" = some (.mismatchedClose, ⟨11, 12⟩, "mismatched closing delimiter") := by cbv
example : failure "f(..).m().n()" = some (.trailingInput, ⟨5, 6⟩, "trailing input") := by cbv
example : failure "<T as Tr>::f(..).m().n()" = some (.trailingInput, ⟨16, 17⟩, "trailing input") := by cbv

end Silmaril.Languages.Rust.Frontend
