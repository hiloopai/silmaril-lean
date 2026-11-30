module

public import Silmaril.Languages.Rust.Grammar.ForLoop.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams
import all Silmaril.Proofs.Languages.Rust.Grammar.Pattern
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Type
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Initializer
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body.Tail

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private abbrev braceSiblings (openBrace closeBrace : Span) (children suffix : List TokenTree) :=
  TokenTree.group .brace openBrace closeBrace children :: suffix

private theorem colonAtBrace (openBrace closeBrace : Span) (children suffix : List TokenTree)
    (eof : Nat) : colonColon ⟨braceSiblings openBrace closeBrace children suffix, eof⟩ = none := by
  cases suffix <;> rfl

private theorem iteratorNameAtom {span openBrace closeBrace : Span} {spelling : String} {name : Ident}
    {children suffix : List TokenTree} (ident : FnTypeParamIdent span spelling name)
    (fuel eof : Nat) :
    parseAtom (fuel + 1) .loopHead
      ⟨.leaf span (.word spelling) :: braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (⟨.path span name [], trivial⟩, ⟨braceSiblings openBrace closeBrace children suffix, eof⟩) := by
  have bare := identifier_complete ident eof (braceSiblings openBrace closeBrace children suffix)
  have nameSpan : name.span = span := by cases ident <;> rfl
  have root : colonColon
      ⟨.leaf span (.word spelling) :: braceSiblings openBrace closeBrace children suffix, eof⟩ =
      none := rfl
  have segment : Parser.pathSegment (parseTy fuel) fuel .expr
        ⟨.leaf span (.word spelling) :: braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (⟨.ident name, none⟩, ⟨braceSiblings openBrace closeBrace children suffix, eof⟩) := by
    simp [Parser.pathSegment, pathName, identNotKeyword ident, punct, bare, colonAtBrace,
      bind, Except.bind, pure, Except.pure, Except.map]
  have notLoop := identNeKeyword ident (keyword := "loop") rfl rfl
  have notWhile := identNeKeyword ident (keyword := "while") rfl rfl
  have notFor := identNeKeyword ident (keyword := "for") rfl rfl
  have notBreak := identNeKeyword ident (keyword := "break") rfl rfl
  have notContinue := identNeKeyword ident (keyword := "continue") rfl rfl
  rw [parseAtom]
  simp [loopLabel, optionalLabel, punct, word, notLoop, notWhile, notFor, notBreak, notContinue,
    group, groupTokens, bind, Except.bind, pure, Except.pure]
  unfold parsePath
  simp only [root, punct, Bool.and_false, Bool.false_eq_true, ite_false, segment, bind, Except.bind]
  rw [pathSteps]
  simp [colonAtBrace, pathAs, identSegment, segmentEnd, PathName.span, nameSpan,
    pure, Except.pure]
  rfl

private theorem iteratorUnitAtom (openParen closeParen openBrace closeBrace : Span)
    (children suffix : List TokenTree) (fuel eof : Nat) :
    parseAtom (fuel + 1) .loopHead ⟨.group .paren openParen closeParen [] ::
      braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (⟨.unit ⟨openParen.startByte, closeParen.endByte⟩, trivial⟩,
        ⟨braceSiblings openBrace closeBrace children suffix, eof⟩) := by
  rw [parseAtom]
  simp [loopLabel, optionalLabel, punct, word, group, groupTokens, bind, Except.bind,
    pure, Except.pure]

private theorem postfixAtBrace (operand : Operand) (openBrace closeBrace : Span)
    (children suffix : List TokenTree) (fuel eof : Nat) :
    parsePostfix (fuel + 1) operand ⟨braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (operand, ⟨braceSiblings openBrace closeBrace children suffix, eof⟩) := by
  rw [parsePostfix]
  rfl

private theorem iteratorTerminalPrefix {token : TokenTree} {operand : Operand}
    {openBrace closeBrace : Span} {children suffix : List TokenTree} {fuel eof : Nat}
    (noAmp : punct '&'
      ⟨token :: braceSiblings openBrace closeBrace children suffix, eof⟩ = none)
    (noStar : punct '*'
      ⟨token :: braceSiblings openBrace closeBrace children suffix, eof⟩ = none)
    (atom : parseAtom (fuel + 1) .loopHead
      ⟨token :: braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (operand, ⟨braceSiblings openBrace closeBrace children suffix, eof⟩)) :
    parsePrefix (fuel + 2) .loopHead
      ⟨token :: braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (operand, ⟨braceSiblings openBrace closeBrace children suffix, eof⟩) := by
  have context : (ExprContext.loopHead == ExprContext.statement) = false := rfl
  rw [parsePrefix, noAmp, noStar]
  simp [atom, context, postfixAtBrace, bind, Except.bind]

private theorem iteratorBorrowModifiers {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) (openBrace closeBrace : Span)
    (children suffix : List TokenTree) (eof : Nat) :
    rawBorrowModifiers ⟨trees ++ braceSiblings openBrace closeBrace children suffix, eof⟩ = none ∧
      mutability ⟨trees ++ braceSiblings openBrace closeBrace children suffix, eof⟩ =
        (.immutable, ⟨trees ++ braceSiblings openBrace closeBrace children suffix, eof⟩) := by
  cases derives with
  | named ident =>
    have notMut := identNeKeyword ident (keyword := "mut") rfl rfl
    simp [rawBorrowModifiers, mutability, word, notMut]
  | unit | shared | mutable => simp [rawBorrowModifiers, mutability, word]

private theorem iteratorTight {trees : List TokenTree} {iterator : Expr} {depth fuel eof : Nat}
    (derives : LetBodyTailExpr trees iterator depth) (openBrace closeBrace : Span)
    (children suffix : List TokenTree) (enough : depth + 1 ≤ fuel) :
    parsePrefix fuel .loopHead ⟨trees ++ braceSiblings openBrace closeBrace children suffix, eof⟩ =
      .ok (⟨iterator, tailNonAssignment derives⟩, ⟨braceSiblings openBrace closeBrace children suffix, eof⟩) := by
  induction derives generalizing fuel with
  | unit =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
    exact iteratorTerminalPrefix rfl rfl (iteratorUnitAtom _ _ openBrace closeBrace children suffix n eof)
  | named ident =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
    exact iteratorTerminalPrefix rfl rfl (iteratorNameAtom ident n eof)
  | shared inner ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨ordinary, mode⟩ := iteratorBorrowModifiers inner openBrace closeBrace children suffix eof
      exact borrowTailPrefix (context := .loopHead) ordinary mode
        (ih (fuel := fuel) (Nat.le_of_succ_le_succ enough))
  | mutable inner ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact borrowTailPrefix (context := .loopHead) (by rfl) (by rfl)
        (ih (fuel := fuel) (Nat.le_of_succ_le_succ enough))

private theorem forIteratorExact {trees rest : List TokenTree} {iterator : Expr} {depth fuel eof : Nat}
    (derives : ForIteratorPrefix trees iterator rest depth) (enough : depth + 2 ≤ fuel) :
    ∃ valid : RightAssociated iterator,
      Parser.parseExpr fuel .loopHead ⟨trees, eof⟩ = .ok (⟨iterator, valid⟩, ⟨rest, eof⟩) := by
  cases derives with
  | @beforeBrace trees children suffix _ _ openBrace closeBrace value =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have tight := iteratorTight (eof := eof) value openBrace closeBrace children suffix
        (Nat.le_of_succ_le_succ enough)
      have context : (ExprContext.loopHead == ExprContext.statement) = false := rfl
      refine ⟨.operand (tailNonAssignment value), ?_⟩
      rw [Parser.parseExpr]
      simp [context, tight, equals, jointPair, punct, bind, Except.bind, pure, Except.pure]

private theorem forLabelAccepted {span : Span} {spelling : String} (h : ForLabelName span spelling) :
    (spelling != "_" && spelling != "static" && isReferenceLifetime spelling) = true := by
  obtain ⟨name, ident, noHash⟩ := h
  have notStatic := identNeKeyword ident (keyword := "static") rfl rfl
  cases ident with
  | plain raw nonempty notHole allowed =>
    simp at noHash
    simp [isReferenceLifetime, raw, nonempty, notHole, notStatic, allowed, noHash]
  | raw raw nonempty notHole allowed =>
    simp at noHash
    have notUnderscore : spelling ≠ "_" := by
      rintro rfl
      simp [rawIdentText] at raw
    simp [isReferenceLifetime, raw, nonempty, notHole, notUnderscore, notStatic, allowed, noHash]

private theorem forStartExact {trees patternInput : List TokenTree} {written : Option LoopLabel}
    {keyword : Span} (derives : ForStart trees written keyword patternInput) (eof : Nat) :
    loopLabel ⟨trees, eof⟩ =
      .ok (written, ⟨.leaf keyword (.word "for") :: patternInput, eof⟩) ∧
      (Cursor.span ⟨trees, eof⟩).startByte = forLoopStartByte written keyword := by
  cases derives with
  | plain => exact ⟨rfl, rfl⟩
  | labeled valid =>
    simp [loopLabel, optionalLabel, punct, label, lifetimeToken, forLabelAccepted valid,
      colon, colonColon, splitSimplePathSeparator, pathSeparatorSpan, Cursor.span,
      TokenTree.span, forLoopStartByte, require, bind, Except.bind, pure, Except.pure]

private theorem forPatternExact {trees rest : List TokenTree} {pattern : Pattern} {inSpan : Span}
    {fuel eof : Nat} (derives : ForPatternHead trees pattern inSpan rest)
    (enough : patternWeight pattern ≤ fuel) :
    forPatternHead fuel ⟨trees, eof⟩ = .ok ((pattern, inSpan), ⟨rest, eof⟩) := by
  cases derives with
  | head parsed =>
    simp [forPatternHead, parsePattern_complete (eof := eof) parsed enough, word, require,
      bind, Except.bind, pure, Except.pure]

private theorem forAtomExact {trees rest : List TokenTree} {expr : Expr} {demand fuel eof : Nat}
    (derives : ForLoopPrefix trees expr rest demand) (enough : demand ≤ fuel) :
    ∃ valid : IsNonAssignment expr,
      parseAtom fuel .expr ⟨trees, eof⟩ = .ok (⟨expr, valid⟩, ⟨rest, eof⟩) := by
  cases derives with
  | loop start head iteratorRule bodyRule =>
    rename_i patternInput iteratorInput children label keyword inSpan openBrace closeBrace
      pattern iterator depth entries ending
    cases fuel with
    | zero => simp [forLoopAtomFuel] at enough
    | succ fuel =>
      simp only [forLoopAtomFuel, Nat.add_one_le_add_one_iff, Nat.max_le] at enough
      obtain ⟨patternFuel, iteratorFuel, bodyFuel⟩ := enough
      obtain ⟨startParsed, loopStart⟩ := forStartExact start eof
      have headParsed := forPatternExact (eof := eof) head patternFuel
      obtain ⟨_, iteratorParsed⟩ := forIteratorExact (eof := eof) iteratorRule iteratorFuel
      have bodyParsed := bodyWithTailExact bodyRule bodyFuel
      rw [parseAtom]
      cases pattern <;>
        simp [startParsed, loopStart, headParsed, iteratorParsed, bodyParsed, word, bracedBlock,
          groupTokens, forLoopAST, require, bind, Except.bind, pure, Except.pure, IsNonAssignment]

public theorem forLoopAtomPrefix_iff {trees suffix rest : List TokenTree} {expected expr : Expr}
    {demand fuel eof endByte : Nat} (derives : ForLoopPrefix trees expected suffix demand)
    (enough : demand ≤ fuel) :
    precedenceAtomPrefix fuel eof trees = .ok (expr, rest, endByte) ↔
      expr = expected ∧ rest = suffix ∧ endByte = eof := by
  obtain ⟨_, parsed⟩ := forAtomExact (eof := eof) derives enough
  simp [precedenceAtomPrefix, parsed, bind, Except.bind, pure, Except.pure, eq_comm]

private theorem forExprExact {trees suffix : List TokenTree} {expr : Expr} {demand fuel eof : Nat}
    (derives : ForLoopPrefix trees expr suffix demand)
    (stop : ForExpressionBoundary suffix) (enough : demand + 2 ≤ fuel) :
    ∃ valid : RightAssociated expr,
      Parser.parseExpr fuel .expr ⟨trees, eof⟩ = .ok (⟨expr, valid⟩, ⟨suffix, eof⟩) := by
  obtain ⟨atomFuel, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
  have sufficient : demand ≤ atomFuel := by omega
  obtain ⟨valid, atom⟩ := forAtomExact (eof := eof) derives sufficient
  have positive : 1 ≤ atomFuel := by
    cases derives
    simp only [forLoopAtomFuel] at sufficient
    omega
  obtain ⟨n, rfl⟩ : ∃ n, atomFuel = n + 1 := ⟨atomFuel - 1, by omega⟩
  have context : (ExprContext.expr == ExprContext.statement) = false := rfl
  have noAmp : punct '&' ⟨trees, eof⟩ = none := by
    cases derives with
    | loop start _ _ _ => cases start <;> rfl
  have noStar : punct '*' ⟨trees, eof⟩ = none := by
    cases derives with
    | loop start _ _ _ => cases start <;> rfl
  have postParsed : parsePostfix (n + 1) ⟨expr, valid⟩ ⟨suffix, eof⟩ =
      .ok (⟨expr, valid⟩, ⟨suffix, eof⟩) := by
    cases stop with
    | eof => exact tailPostfix ⟨expr, valid⟩ none n eof
    | semicolon => exact noSuffixAtSemi ⟨expr, valid⟩ n eof _ _ _
  have pre : parsePrefix (n + 2) .expr ⟨trees, eof⟩ =
      .ok (⟨expr, valid⟩, ⟨suffix, eof⟩) := by
    rw [parsePrefix, noAmp, noStar]
    simp [atom, context, postParsed, bind, Except.bind]
  have noAssign : equals ⟨suffix, eof⟩ = none := by
    cases stop with
    | eof => rfl
    | semicolon => exact noEqualsAtSemi _ _ _ eof
  refine ⟨.operand valid, ?_⟩
  rw [Parser.parseExpr]
  simp [context, pre, noAssign, bind, Except.bind, pure, Except.pure]

public theorem legacyForLoopPrefix_iff {trees suffix rest : List TokenTree} {expected expr : Expr}
    {demand fuel eof : Nat} (derives : ForLoopPrefix trees expected suffix demand)
    (stop : ForExpressionBoundary suffix) (enough : demand + 2 ≤ fuel) :
    expressionPrefix .legacy fuel eof trees = .ok (expr, rest) ↔
      expr = expected ∧ rest = suffix := by
  obtain ⟨_, parsed⟩ := forExprExact (eof := eof) derives stop enough
  rw [expressionPrefix_legacy]
  simp [localLetInitPrefix, parsed, bind, Except.bind, pure, Except.pure, eq_comm]
  exact ⟨fun h => Prod.mk.inj (Except.ok.inj h), fun ⟨rfl, rfl⟩ => rfl⟩

public theorem parseExprTreesFor_iff {trees : List TokenTree} {expected expr : Expr}
    {demand eof : Nat} (derives : ForLoopPrefix trees expected [] demand)
    (enough : demand + 2 ≤ 8 * eof + 16) :
    parseExprTrees eof trees = .ok expr ↔ expr = expected := by
  obtain ⟨_, parsed⟩ := forExprExact (eof := eof) derives .eof enough
  simp [parseExprTrees, expression, budget, parsed, finish, bind, Except.bind,
    pure, Except.pure, Except.map, eq_comm]

end Silmaril.Proofs.Languages.Rust.Grammar
