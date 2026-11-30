module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Tail.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Type
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Initializer
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private abbrev Ending := Option (Span × Spacing)

private def endingTokens : Ending → List TokenTree
  | none => []
  | some (span, spacing) => [semiToken span spacing]

private theorem endingColon (ending : Ending) (eof : Nat) :
    colonColon ⟨endingTokens ending, eof⟩ = none := by
  rcases ending with _ | ⟨span, spacing⟩ <;> rfl

private theorem nameTailAtom {span : Span} {spelling : String} {name : Ident}
    (ident : FnTypeParamIdent span spelling name) (ending : Ending) (fuel eof : Nat)
    (context : ExprContext) :
    parseAtom (fuel + 1) context ⟨.leaf span (.word spelling) :: endingTokens ending, eof⟩ =
      .ok (⟨.path span name [], trivial⟩, ⟨endingTokens ending, eof⟩) := by
  have bare := identifier_complete ident eof (endingTokens ending)
  have nameSpan : name.span = span := by cases ident <;> rfl
  have root : colonColon ⟨.leaf span (.word spelling) :: endingTokens ending, eof⟩ = none := by
    rcases ending with _ | ⟨semi, spacing⟩ <;> rfl
  have segment : Parser.pathSegment (parseTy fuel) fuel .expr
        ⟨.leaf span (.word spelling) :: endingTokens ending, eof⟩ =
      .ok (⟨.ident name, none⟩, ⟨endingTokens ending, eof⟩) := by
    simp [Parser.pathSegment, pathName, identNotKeyword ident, punct, bare, endingColon,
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
  simp [endingColon, pathAs, identSegment, segmentEnd, PathName.span, nameSpan,
    pure, Except.pure]
  rfl

private theorem unitTailAtom (openSpan closeSpan : Span) (ending : Ending) (fuel eof : Nat)
    (context : ExprContext) :
    parseAtom (fuel + 1) context
      ⟨.group .paren openSpan closeSpan [] :: endingTokens ending, eof⟩ =
      .ok (⟨.unit ⟨openSpan.startByte, closeSpan.endByte⟩, trivial⟩, ⟨endingTokens ending, eof⟩) := by
  rw [parseAtom]
  simp [loopLabel, optionalLabel, punct, word, group, groupTokens, bind, Except.bind,
    pure, Except.pure]

private theorem tailNonAssignment {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) : IsNonAssignment expr := by
  cases derives <;> trivial

private theorem tailNotLoop {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) : isLoopExpr expr = false := by
  cases derives <;> rfl

private theorem noTailBorrowModifiers {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) (ending : Ending) (eof : Nat) :
    rawBorrowModifiers ⟨trees ++ endingTokens ending, eof⟩ = none ∧
      mutability ⟨trees ++ endingTokens ending, eof⟩ =
        (.immutable, ⟨trees ++ endingTokens ending, eof⟩) := by
  cases derives with
  | named ident =>
    have notMut := identNeKeyword ident (keyword := "mut") rfl rfl
    rcases ending with _ | ⟨semi, spacing⟩ <;>
      simp [endingTokens, rawBorrowModifiers, mutability, word, notMut]
  | unit | shared | mutable => simp [rawBorrowModifiers, mutability, word]

private theorem tailPostfix (operand : Operand) (ending : Ending) (fuel eof : Nat) :
    parsePostfix (fuel + 1) operand ⟨endingTokens ending, eof⟩ =
      .ok (operand, ⟨endingTokens ending, eof⟩) := by
  rcases ending with _ | ⟨semi, spacing⟩
  · rw [parsePostfix]
    rfl
  · exact noSuffixAtSemi operand fuel eof semi spacing []

private theorem terminalTailPrefix {token : TokenTree} {operand : Operand}
    {ending : Ending} {fuel eof : Nat} {context : ExprContext}
    (noAmp : punct '&' ⟨token :: endingTokens ending, eof⟩ = none)
    (noStar : punct '*' ⟨token :: endingTokens ending, eof⟩ = none)
    (notLoop : isLoopExpr operand.val = false)
    (atom : parseAtom (fuel + 1) context ⟨token :: endingTokens ending, eof⟩ =
      .ok (operand, ⟨endingTokens ending, eof⟩)) :
    parsePrefix (fuel + 2) context ⟨token :: endingTokens ending, eof⟩ =
      .ok (operand, ⟨endingTokens ending, eof⟩) := by
  rw [parsePrefix, noAmp, noStar]
  simp [atom, notLoop, tailPostfix, bind, Except.bind]

private theorem borrowTailPrefix {trees : List TokenTree} {amp : Span} {spacing : Spacing}
    {fuel eof : Nat} {context : ExprContext} {mode : Mutability} {operand : Operand}
    {after rest : Cursor} (ordinary : rawBorrowModifiers ⟨trees, eof⟩ = none)
    (qualifier : mutability ⟨trees, eof⟩ = (mode, after))
    (parsed : parsePrefix fuel context.operand after = .ok (operand, rest)) :
    parsePrefix (fuel + 1) context ⟨.leaf amp (.punct '&' spacing) :: trees, eof⟩ =
      .ok (⟨.borrow ⟨amp.startByte, operand.val.span.endByte⟩ mode operand.val, trivial⟩, rest) := by
  have opening : punct '&' ⟨.leaf amp (.punct '&' spacing) :: trees, eof⟩ =
      some (amp, ⟨trees, eof⟩) := by simp [punct]
  rw [parsePrefix, opening]
  simp [ordinary, qualifier, parsed, bind, Except.bind, pure, Except.pure]

private theorem tailPrefix {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) (ending : Ending) (eof : Nat)
    {fuel : Nat} (enough : depth + 1 ≤ fuel) (context : ExprContext) :
    parsePrefix fuel context ⟨trees ++ endingTokens ending, eof⟩ =
      .ok (⟨expr, tailNonAssignment derives⟩, ⟨endingTokens ending, eof⟩) := by
  induction derives generalizing fuel context with
  | unit =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
    exact terminalTailPrefix rfl rfl rfl (unitTailAtom _ _ ending n eof context)
  | named ident =>
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
    exact terminalTailPrefix rfl rfl rfl (nameTailAtom ident ending n eof context)
  | shared inner ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨ordinary, mode⟩ := noTailBorrowModifiers inner ending eof
      exact borrowTailPrefix ordinary mode (ih (by omega) context.operand)
  | mutable inner ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact borrowTailPrefix (by rfl) (by rfl) (ih (by omega) context.operand)

private theorem tailInputHead {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) (ending : Ending) (eof : Nat) :
    (trees ++ endingTokens ending).isEmpty = false ∧
      punct ';' ⟨trees ++ endingTokens ending, eof⟩ = none ∧
      word "let" ⟨trees ++ endingTokens ending, eof⟩ = none ∧
      group .brace ⟨trees ++ endingTokens ending, eof⟩ = none := by
  cases derives with
  | named ident =>
    have notLet := identNeKeyword ident (keyword := "let") rfl rfl
    simp [punct, word, notLet, group, groupTokens]
  | unit | shared | mutable => simp [punct, word, group, groupTokens]

private theorem tailExpr {trees : List TokenTree} {expr : Expr} {depth fuel eof : Nat}
    (derives : LetBodyTailExpr trees expr depth) (ending : Ending)
    (enough : depth + 2 ≤ fuel) :
    Parser.parseExpr fuel .statement ⟨trees ++ endingTokens ending, eof⟩ =
      .ok (⟨expr, .operand (tailNonAssignment derives)⟩, ⟨endingTokens ending, eof⟩) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    have parsed := tailPrefix derives ending eof (Nat.le_of_succ_le_succ enough) .statement
    have noBrace := (tailInputHead derives ending eof).2.2.2
    have noAssign : equals ⟨endingTokens ending, eof⟩ = none := by
      rcases ending with _ | ⟨semi, spacing⟩
      · rfl
      · exact noEqualsAtSemi semi spacing [] eof
    rw [Parser.parseExpr]
    simp [noBrace, parsed, tailNotLoop derives, noAssign, bind, Except.bind, pure, Except.pure]

private theorem tailNotLocalExtern {trees : List TokenTree} {expr : Expr} {depth : Nat}
    (derives : LetBodyTailExpr trees expr depth) (ending : Ending) (fuel eof : Nat) :
    localExternStmtPrefix (fuel + 1) eof (trees ++ endingTokens ending) = .ok none := by
  cases derives with
  | named ident =>
    have notUnsafe := identNeKeyword ident (keyword := "unsafe") rfl rfl
    rcases ending with _ | ⟨semi, spacing⟩ <;>
      simp [localExternStmtPrefix, localExternAttrs, endingTokens, semiToken, *]
  | unit | shared | mutable => rfl

private theorem endingExact {trees : List TokenTree} {ending : LetBodyEnding} {fuel eof : Nat}
    (derives : LetBodyEnd trees ending) (enough : ending.requiredFuel ≤ fuel) :
    parseBlockContents fuel ⟨trees, eof⟩ = .ok (ending.statements, ending.tailExpr) := by
  cases derives with
  | empty => exact bodyContentsExact .empty enough
  | tail value =>
    cases fuel with
    | zero => simp [LetBodyEnding.requiredFuel] at enough
    | succ fuel =>
      have exprFuel := Nat.le_of_succ_le_succ enough
      have parsed := tailExpr (eof := eof) value none exprFuel
      have noExtern := tailNotLocalExtern value none fuel eof
      obtain ⟨nonempty, noSemi, noLet, _⟩ := tailInputHead value none eof
      simp only [endingTokens, List.append_nil] at parsed nonempty noSemi noLet noExtern
      rw [parseBlockContents]
      simp [nonempty, noSemi, noLet, noExtern, parsed, LetBodyEnding.statements, LetBodyEnding.tailExpr,
        bind, Except.bind, pure, Except.pure]
  | @terminated trees expr depth span spacing value =>
    cases fuel with
    | zero => simp [LetBodyEnding.requiredFuel] at enough
    | succ fuel =>
      have exprFuel := Nat.le_of_succ_le_succ enough
      have parsed := tailExpr (eof := eof) value (some (span, spacing)) exprFuel
      have noExtern := tailNotLocalExtern value (some (span, spacing)) fuel eof
      obtain ⟨nonempty, noSemi, noLet, _⟩ := tailInputHead value (some (span, spacing)) eof
      simp only [endingTokens] at parsed nonempty noSemi noLet noExtern
      have empty : parseBlockContents fuel ⟨[], eof⟩ = .ok ([], none) :=
        bodyContentsExact .empty (by show 1 ≤ fuel; omega)
      rw [parseBlockContents]
      simp only [noSemi]
      simp [nonempty, noLet, noExtern, parsed, empty, require, punct,
        LetBodyEnding.statements, LetBodyEnding.tailExpr, bind, Except.bind, pure, Except.pure]

private theorem bodyWithTailExact {trees : List TokenTree} {entries : List LetBodyEntry}
    {ending : LetBodyEnding} {eof : Nat}
    (derives : InitializedLetBodyWithTail eof trees entries ending) {fuel : Nat}
    (enough : initializedLetBodyWithTailFuel entries ending ≤ fuel) :
    parseBlockContents fuel ⟨trees, eof⟩ =
      .ok (entries.map (·.statement) ++ ending.statements, ending.tailExpr) := by
  induction derives generalizing fuel with
  | finish last => exact endingExact last enough
  | @cons trees rest entry entries ending decl tail ih =>
    cases fuel with
    | zero => simp [initializedLetBodyWithTailFuel] at enough
    | succ fuel =>
      have bounds : entry.requiredFuel ≤ fuel ∧ initializedLetBodyWithTailFuel entries ending ≤ fuel := by
        simpa only [initializedLetBodyWithTailFuel, List.foldr_cons, Nat.add_one_le_add_one_iff,
          Nat.max_le] using enough
      obtain ⟨span, input, rfl, step⟩ := declarationStep decl bounds.1
      have next := ih bounds.2
      rw [parseBlockContents]
      simp [punct, word, step, next, bind, Except.bind, pure, Except.pure]

private theorem blockWithTailExact {fuel outerEof : Nat} {openSpan closeSpan : Span}
    {children suffix : List TokenTree} {entries : List LetBodyEntry} {ending : LetBodyEnding}
    (derives : InitializedLetBodyWithTail closeSpan.startByte children entries ending)
    (enough : initializedLetBodyWithTailFuel entries ending ≤ fuel) :
    parseBlock (fuel + 1) ⟨.group .brace openSpan closeSpan children :: suffix, outerEof⟩ =
      .ok (.mk ⟨openSpan.startByte, closeSpan.endByte⟩
        (entries.map (·.statement) ++ ending.statements) ending.tailExpr, ⟨suffix, outerEof⟩) := by
  have body := bodyWithTailExact derives enough
  rw [parseBlock]
  simp [bracedBlock, groupTokens, require, body, bind, Except.bind, pure, Except.pure]

private theorem bracedWithTailExpr {fuel eof : Nat} {openSpan closeSpan : Span}
    {children : List TokenTree} {entries : List LetBodyEntry} {ending : LetBodyEnding}
    (derives : InitializedLetBodyWithTail closeSpan.startByte children entries ending)
    (enough : initializedLetBodyWithTailFuel entries ending ≤ fuel) :
    Parser.parseExpr (fuel + 4) .expr ⟨[.group .brace openSpan closeSpan children], eof⟩ =
      .ok (⟨.block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩
        (entries.map (·.statement) ++ ending.statements) ending.tailExpr), .operand trivial⟩,
        ⟨[], eof⟩) := by
  let trees : List TokenTree := [.group .brace openSpan closeSpan children]
  let block : Block := .mk ⟨openSpan.startByte, closeSpan.endByte⟩
    (entries.map (·.statement) ++ ending.statements) ending.tailExpr
  have braced : parseBlock (fuel + 1) ⟨trees, eof⟩ = .ok (block, ⟨[], eof⟩) :=
    blockWithTailExact derives enough
  have atom : parseAtom (fuel + 2) .expr ⟨trees, eof⟩ =
      .ok (⟨.block block, trivial⟩, ⟨[], eof⟩) := by
    rw [parseAtom]
    simp [trees, loopLabel, optionalLabel, word, punct, group, groupTokens, braced,
      bind, Except.bind, pure, Except.pure]
  have pre : parsePrefix (fuel + 3) .expr ⟨trees, eof⟩ =
      .ok (⟨.block block, trivial⟩, ⟨[], eof⟩) := by
    rw [parsePrefix]
    simp [trees, punct, atom, isLoopExpr, bind, Except.bind]
    rw [parsePostfix]
    rfl
  change Parser.parseExpr (fuel + 4) .expr ⟨trees, eof⟩ =
    .ok (⟨.block block, .operand trivial⟩, ⟨[], eof⟩)
  rw [Parser.parseExpr]
  have expressionContext : (ExprContext.expr == ExprContext.statement) = false := rfl
  simp [expressionContext, pre, equals, jointPair, punct, bind, Except.bind, pure, Except.pure]

public theorem groupedInitializedLetBodyWithTail_iff {eof : Nat} {openSpan closeSpan : Span}
    {children : List TokenTree} {entries : List LetBodyEntry} {ending : LetBodyEnding} {expr : Expr}
    (derives : InitializedLetBodyWithTail closeSpan.startByte children entries ending)
    (enough : initializedLetBodyWithTailFuel entries ending ≤ 8 * eof + 12) :
    parseExprTrees eof [.group .brace openSpan closeSpan children] = .ok expr ↔
      expr = .block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩
        (entries.map (·.statement) ++ ending.statements) ending.tailExpr) := by
  have run := bracedWithTailExpr (eof := eof) (openSpan := openSpan) derives enough
  simp [parseExprTrees, expression, budget, run, finish, bind, Except.bind,
    pure, Except.pure, Except.map, eq_comm]

end Silmaril.Proofs.Languages.Rust.Grammar
