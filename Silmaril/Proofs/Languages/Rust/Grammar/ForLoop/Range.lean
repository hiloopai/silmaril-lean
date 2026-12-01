module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Range.Parser
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.SelectedRange.Thms
import Silmaril.Languages.Rust.Grammar.Pattern.Thms
import all Silmaril.Languages.Rust.Grammar.ForLoop.Range.Parser
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Proofs.Languages.Rust.Grammar.ForLoop
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body.Tail

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem decimalNoDot (span : Span) (digits : String) (rest : List TokenTree) :
    ¬ RangeDotPrefix (.leaf span (.decimal digits) :: rest) := by
  rintro ⟨_, _, written, _⟩
  cases written

private theorem selectedDecimal (span : Span) (digits : String) {rest : List TokenTree} (fuel eof : Nat)
    (noCall : ¬ StartsCall rest) (noMethod : ¬ StartsMethodDot rest) :
    SelectedTightPrefix eof (fuel + 2) (.leaf span (.decimal digits) :: rest)
      (.inl (.natLit span digits)) rest := by
  have noGroup : ¬ BeginsSelectedRangeGroup (.leaf span (.decimal digits) :: rest) := by
    rintro ⟨_, _, _, _, impossible, _⟩
    cases impossible
  have noNamedCall : ¬ BeginsSelectedRangeCall (.leaf span (.decimal digits) :: rest) := by
    rintro ⟨_, _, _, _, _, _, impossible, _⟩
    cases impossible
  refine .legacy ?_ (.atomWithSuffix ?_ ?_ ?_ (.stop noCall noMethod))
  · repeat' apply And.intro
    all_goals first | exact noGroup | exact noNamedCall | intro selected; cases selected
  · rintro ⟨_, _, _, impossible⟩
    cases impossible
  · rintro ⟨_, _, _, impossible⟩
    cases impossible
  · unfold ProductionPrecedenceAtom precedenceAtomPrefix
    rw [parseAtom]
    simp [loopLabel, optionalLabel, punct, word, group, groupTokens, bind, Except.bind,
      pure, Except.pure]

private theorem selectedDecimalStart {trees dots afterOperator : List TokenTree}
    {start : Option Expr} {operator : RangeOperator} (lhs : RangeEndpointPrefix trees start dots)
    (written : RangeOperatorPrefix dots operator afterOperator) (fuel eof : Nat) :
    SelectedRangeStart eof (fuel + 2) trees (start.map Sum.inl) dots := by
  cases lhs with
  | omitted _ => exact .omitted
  | decimal =>
    rename_i span digits
    refine .written (decimalNoDot span digits dots) (selectedDecimal span digits fuel eof ?_ ?_)
    · rintro ⟨_, _, _, _, impossible⟩
      cases written <;> cases impossible
    · rintro ⟨_, missing⟩
      cases written <;> exact missing ⟨_, _, _, _, rfl⟩

private theorem selectedDecimalEnd {trees : List TokenTree} {stop : Option Expr}
    {operator : RangeOperator} (rhs : RangeEndpointPrefix trees stop [])
    (endRequired : operator.kind = .inclusive → stop.isSome = true) (fuel eof : Nat) :
    SelectedRangeEnd eof (fuel + 2) operator trees (stop.map Sum.inl) [] := by
  cases rhs with
  | @decimal span digits _ =>
    refine .written (by intro impossible; cases impossible)
      (decimalNoDot span digits []) (selectedDecimal span digits fuel eof ?_ ?_) .eof
    · rintro ⟨_, _, _, _, impossible⟩
      cases impossible
    · rintro ⟨⟨_, _, _, impossible⟩, _⟩
      cases impossible
  | omitted _ =>
    refine .omitted ?_ .eof
    cases kind : operator.kind with
    | exclusive => rfl
    | inclusive => cases endRequired kind

private theorem decimalSelectedExact {trees : List TokenTree} {iterator : RangeExpr} {fuel eof : Nat}
    (derives : RangeExprPrefix trees iterator []) (enough : 3 ≤ fuel) :
    expressionPrefix .ranges fuel eof trees = .ok (.range iterator, []) := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 3 := ⟨fuel - 3, by omega⟩
  have output (start stop : Option Expr) (operator : RangeOperator) :
      RangeEnabledExpr.fromRange (start.map Sum.inl) operator (stop.map Sum.inl) =
        .range ⟨start, operator, stop⟩ := by
    cases start <;> cases stop <;> rfl
  cases derives with
  | range lhs written rhs endRequired _ =>
    simpa only [output] using expressionPrefix_ranges_of_derivation
      (.range (selectedDecimalStart lhs written n eof) written (selectedDecimalEnd rhs endRequired n eof))

private theorem splitAtDecimalRange {trees : List TokenTree} {iterator : RangeExpr}
    (derives : RangeExprPrefix trees iterator []) (body : RangeForBody) :
    splitRangeForBody (trees ++ body.trees) = some (trees, body) := by
  cases derives with
  | range lhs written rhs _ _ =>
    cases lhs <;> cases written <;> cases rhs <;> rfl

private theorem decimalBoundFlags {trees : List TokenTree} {iterator : RangeExpr}
    (derives : RangeExprPrefix trees iterator []) :
    isDecimalBound iterator.start = true ∧ isDecimalBound iterator.stop = true := by
  cases derives with
  | range lhs _ rhs _ _ => cases lhs <;> cases rhs <;> exact ⟨rfl, rfl⟩

private theorem rangeForIteratorExact {trees children suffix : List TokenTree}
    {openBrace closeBrace : Span} {iterator : RangeExpr} {fuel eof : Nat}
    (derives : RangeForIteratorPrefix trees iterator (.group .brace openBrace closeBrace children :: suffix))
    (enough : 3 ≤ fuel) :
    rangeForIterator fuel eof trees = .ok (iterator, ⟨openBrace, closeBrace, children, suffix⟩) := by
  cases derives with
  | beforeBrace decimalRange =>
    have split := splitAtDecimalRange decimalRange ⟨openBrace, closeBrace, children, suffix⟩
    have selected := decimalSelectedExact (eof := openBrace.startByte) decimalRange enough
    simp only [RangeForBody.trees] at split
    simp [rangeForIterator, split, selected, decimalBoundFlags decimalRange,
      bind, Except.bind, pure, Except.pure]

private theorem rangeForHeaderExact {trees children suffix : List TokenTree}
    {openBrace closeBrace : Span} {header : RangeForHeader} {fuel eof : Nat}
    (derives : RangeForHeaderPrefix trees header (.group .brace openBrace closeBrace children :: suffix))
    (patternFuel : patternWeight header.pattern ≤ fuel) (iteratorFuel : 3 ≤ fuel) :
    rangeForHeader fuel eof trees = .ok (header, ⟨openBrace, closeBrace, children, suffix⟩) := by
  cases derives with
  | header start pattern iterator =>
    have label := (forStartExact start eof).1
    have head := Silmaril.Languages.Rust.Grammar.forPatternHeadPrefix_complete (eofByte := eof) pattern patternFuel
    have range := rangeForIteratorExact (eof := eof) iterator iteratorFuel
    simp [rangeForHeader, label, head, range, bind, Except.bind, pure, Except.pure]

public theorem parseRangeForHeaderPrefix_iff {trees children suffix rest : List TokenTree}
    {openBrace closeBrace : Span} {expected result : RangeForHeader} {fuel eof : Nat}
    (derives : RangeForHeaderPrefix trees expected (.group .brace openBrace closeBrace children :: suffix))
    (enough : max (patternWeight expected.pattern) 3 ≤ fuel) :
    parseRangeForHeaderPrefix fuel eof trees = .ok (result, rest) ↔
      result = expected ∧ rest = .group .brace openBrace closeBrace children :: suffix := by
  obtain ⟨patternFuel, iteratorFuel⟩ := Nat.max_le.mp enough
  have head := rangeForHeaderExact (eof := eof) derives patternFuel iteratorFuel
  simp [parseRangeForHeaderPrefix, head, RangeForBody.trees, bind, Except.bind,
    pure, Except.pure, eq_comm]

public theorem parseRangeForPrefix_iff {trees suffix rest : List TokenTree}
    {expected result : RangeForLoop} {demand fuel eof : Nat}
    (derives : RangeForPrefix trees expected suffix demand) (enough : demand ≤ fuel) :
    parseRangeForPrefix fuel eof trees = .ok (result, rest) ↔
      result = expected ∧ rest = suffix := by
  cases derives with
  | loop header body =>
    rename_i children headerData openBrace closeBrace entries ending
    simp only [Nat.max_le] at enough
    obtain ⟨⟨patternFuel, iteratorFuel⟩, bodyFuel⟩ := enough
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have head := rangeForHeaderExact (eof := eof) header patternFuel iteratorFuel
    have block := blockWithTailExact (outerEof := eof) (openSpan := openBrace) (suffix := suffix)
      body (Nat.le_of_succ_le_succ bodyFuel)
    simp [parseRangeForPrefix, head, RangeForBody.trees, blockPrefixWithFuel, block,
      bind, Except.bind, pure, Except.pure, eq_comm]

end Silmaril.Proofs.Languages.Rust.Grammar
