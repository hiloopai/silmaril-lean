module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.ForLoop.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
import all Silmaril.Proofs.Languages.Rust.Grammar.ForLoop

/-! # Checked for header, body and suffix fixtures -/

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def identAt (start stop : Nat) (name : String) (raw := false) : Ident :=
  ⟨⟨start, stop⟩, name, raw⟩

private def pathAt (start stop : Nat) (name : String) (raw := false) : Expr :=
  .path ⟨start, stop⟩ (identAt start stop name raw) []

private def wordAt (start stop : Nat) (spelling : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word spelling)

private def punctAt (start : Nat) (ch : Char) (spacing := Spacing.alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def unitAt (start : Nat) : TokenTree :=
  .group .paren ⟨start, start + 1⟩ ⟨start + 1, start + 2⟩ []

private def firstTokens (base : Nat) : List TokenTree :=
  [wordAt (base + 1) (base + 4) "let", wordAt (base + 5) (base + 6) "x",
    punctAt (base + 6) ':', unitAt (base + 8), punctAt (base + 10) '=',
    unitAt (base + 11), punctAt (base + 13) ';']

private def firstEntry (base : Nat) : LetBodyEntry :=
  let name := identAt (base + 5) (base + 6) "x"
  ⟨.ident name, .letBind ⟨base + 1, base + 14⟩ ⟨name.span, name, .immutable⟩
      (some (.unit ⟨base + 8, base + 10⟩)) (.unit ⟨base + 11, base + 13⟩), 1, 1⟩

private theorem firstDerives (base eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (firstTokens base ++ suffix) (firstEntry base) suffix := by
  refine .statement
    (.ident (.plain (by decide) (by decide) (by decide) (by decide)) ?_ ?_)
    (.written (.colon ?_) ⟨rfl, 1, .unit (.equals ?_), Nat.le_refl 1⟩)
    (.equals ?_) .unit (.named (.ident _))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · intro fields
    cases fields
  · rintro ⟨_, _, sep⟩
    cases sep
  · intro fused
    cases fused
  · intro fused
    cases fused

private def secondTokens (base : Nat) : List TokenTree :=
  [wordAt (base + 15) (base + 18) "let", wordAt (base + 19) (base + 20) "_",
    punctAt (base + 20) '=' .joint, punctAt (base + 21) '&',
    wordAt (base + 22) (base + 23) "x", punctAt (base + 23) ';']

private def secondEntry (base : Nat) : LetBodyEntry :=
  let pattern := Pattern.wildcard ⟨base + 19, base + 20⟩
  ⟨pattern, .letPattern ⟨base + 15, base + 24⟩ ⟨base + 15, base + 18⟩ pattern
    ⟨base + 20, base + 21⟩ (.borrow ⟨base + 21, base + 23⟩ .immutable
      (pathAt (base + 22) (base + 23) "x")) ⟨base + 23, base + 24⟩, 0, 2⟩

private theorem secondDerives (base eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (secondTokens base ++ suffix) (secondEntry base) suffix := by
  refine .statement .wildcard (.omitted ?_) (.equals ?_)
    (.shared (.named (.plain (by decide) (by decide) (by decide) (by decide)))) .wildcard
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

private def tailTokens (base : Nat) : List TokenTree :=
  [punctAt (base + 25) '&', wordAt (base + 26) (base + 27) "x"]

private def tailValue (base : Nat) : Expr :=
  .borrow ⟨base + 25, base + 27⟩ .immutable (pathAt (base + 26) (base + 27) "x")

private theorem tailDerives (base : Nat) : LetBodyTailExpr (tailTokens base) (tailValue base) 2 :=
  .shared (.named (.plain (by decide) (by decide) (by decide) (by decide)))

private def declarations (base : Nat) : List LetBodyEntry := [firstEntry base, secondEntry base]

private theorem bodyDerives (base eof : Nat) {tokens : List TokenTree} {ending : LetBodyEnding}
    (last : LetBodyEnd tokens ending) :
    InitializedLetBodyWithTail eof (firstTokens base ++ (secondTokens base ++ tokens))
      (declarations base) ending :=
  .cons (firstDerives base eof _) (.cons (secondDerives base eof _) (.finish last))

private def iteratorTokens : List TokenTree :=
  [punctAt 12 '&' .joint, punctAt 13 '&', wordAt 14 17 "mut", wordAt 18 21 "raw"]

private def iterator : Expr :=
  .borrow ⟨12, 21⟩ .immutable (.borrow ⟨13, 21⟩ .mutable (pathAt 18 21 "raw"))

private theorem iteratorDerives : LetBodyTailExpr iteratorTokens iterator 3 :=
  .shared (.mutable (.named (.plain (by decide) (by decide) (by decide) (by decide))))

example (children suffix : List TokenTree) (openBrace closeBrace : Span) (eof : Nat) :
    ∃ valid : RightAssociated iterator,
      Parser.parseExpr 5 .loopHead
        ⟨iteratorTokens ++ .group .brace openBrace closeBrace children :: suffix, eof⟩ =
      .ok (⟨iterator, valid⟩, ⟨.group .brace openBrace closeBrace children :: suffix, eof⟩) :=
  Proofs.Languages.Rust.Grammar.forIteratorExact (.beforeBrace iteratorDerives) (by decide)

private def plainTokens : List TokenTree :=
  [wordAt 0 3 "for", wordAt 4 8 "r#λ", wordAt 9 11 "in"] ++
  iteratorTokens ++ [.group .brace ⟨22, 23⟩ ⟨49, 50⟩
    (firstTokens 22 ++ (secondTokens 22 ++ tailTokens 22))]

private def plainLoop : Expr :=
  .forExpr ⟨0, 50⟩ none ⟨0, 3⟩ (identAt 4 8 "λ" true) ⟨9, 11⟩ iterator ⟨22, 23⟩ ⟨49, 50⟩
    (.mk ⟨22, 50⟩ [(firstEntry 22).statement, (secondEntry 22).statement] (some (tailValue 22)))

private theorem plainDerives (suffix : List TokenTree) :
    ForLoopPrefix (plainTokens ++ suffix) plainLoop suffix 8 := by
  refine .loop (openBrace := ⟨22, 23⟩) (closeBrace := ⟨49, 50⟩) .plain
    (.head (.ident (.raw (spelling := "r#λ") (text := "λ")
      (by decide) (by decide) (by decide) (by decide)) ?_ ?_))
    (.beforeBrace iteratorDerives) (bodyDerives 22 49 (.tail (tailDerives 22)))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · intro fields
    cases fields

example (suffix : List TokenTree) (eof : Nat) :
    Parser.precedenceAtomPrefix 8 eof (plainTokens ++ suffix) = .ok (plainLoop, suffix, eof) :=
  (forLoopAtomPrefix_iff (plainDerives suffix) (by decide)).mpr ⟨rfl, rfl, rfl⟩

example (suffix : List TokenTree) (eof : Nat) :
    Parser.expressionPrefix .legacy 10 eof (plainTokens ++ punctAt 50 ';' :: suffix) =
      .ok (plainLoop, punctAt 50 ';' :: suffix) :=
  (legacyForLoopPrefix_iff (plainDerives _) .semicolon (by decide)).mpr ⟨rfl, rfl⟩

example : Parser.expressionPrefix .legacy 9 50 plainTokens =
    .error ⟨.parse, .unsupported, ⟨48, 49⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : parseExprTrees 50 plainTokens = .ok plainLoop :=
  (parseExprTreesFor_iff (plainDerives []) (by decide)).mpr rfl

private def label : LoopLabel := ⟨⟨⟨0, 1⟩, ⟨1, 5⟩, "r#λ"⟩, ⟨5, 6⟩⟩

private def tuplePattern : Pattern :=
  .tupleStruct (identAt 11 15 "Pair") ⟨15, 16⟩
    [.wildcard ⟨16, 17⟩, .mutIdent ⟨18, 21⟩ (identAt 22 23 "x")] [⟨17, 18⟩] ⟨23, 24⟩

private def labeledTokens : List TokenTree :=
  [punctAt 0 '\'' .joint, wordAt 1 5 "r#λ", punctAt 5 ':', wordAt 7 10 "for",
    wordAt 11 15 "Pair", .group .paren ⟨15, 16⟩ ⟨23, 24⟩
      [wordAt 16 17 "_", punctAt 17 ',', wordAt 18 21 "mut", wordAt 22 23 "x"],
    wordAt 25 27 "in", unitAt 28, .group .brace ⟨31, 32⟩ ⟨59, 60⟩
      (firstTokens 31 ++ (secondTokens 31 ++ (tailTokens 31 ++ [punctAt 58 ';'])))]

private def labeledLoop : Expr :=
  .forPattern ⟨0, 60⟩ (some label) ⟨7, 10⟩ tuplePattern ⟨25, 27⟩ (.unit ⟨28, 30⟩)
    ⟨31, 32⟩ ⟨59, 60⟩
    (.mk ⟨31, 60⟩ [(firstEntry 31).statement, (secondEntry 31).statement,
      .exprSemi ⟨56, 59⟩ (tailValue 31)] none)

private theorem labeledDerives : ForLoopPrefix labeledTokens labeledLoop [] 8 := by
  refine .loop (openBrace := ⟨31, 32⟩) (closeBrace := ⟨59, 60⟩)
    (.labeled ⟨identAt 1 5 "λ" true,
      .raw (spelling := "r#λ") (by decide) (by decide) (by decide) (by decide), by decide⟩)
    (.head (.tupleStruct (.plain (text := "Pair") (by decide) (by decide) (by decide) (by decide))
      (.comma .wildcard
        (.last (.mutIdent (.plain (text := "x") (by decide) (by decide) (by decide) (by decide)) ?_)))))
    (.beforeBrace .unit) (bodyDerives 31 59 (.terminated (span := ⟨58, 59⟩) (spacing := .alone) (tailDerives 31)))
  intro bad
  cases bad with
  | separator separator => cases separator

example : parseExprTrees 60 labeledTokens = .ok labeledLoop :=
  (parseExprTreesFor_iff labeledDerives (by decide)).mpr rfl

private def plainSource : String := "for r#λ in &&mut raw {let x: ()=(); let _=&x; &x}"
private def labeledSource : String := "'r#λ: for Pair(_,mut x) in () {let x: ()=(); let _=&x; &x;}"

example : (lex plainSource).bind group = .ok ⟨.rust2024V1, 50, plainTokens⟩ := by cbv
example : (lex labeledSource).bind group = .ok ⟨.rust2024V1, 60, labeledTokens⟩ := by cbv
example : Frontend.parseExpr plainSource = .ok plainLoop := by cbv
example : Frontend.parseExpr labeledSource = .ok labeledLoop := by cbv

private def legacyPrefix (source : String) : Except Diagnostic (Expr × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.expressionPrefix .legacy 10 stream.eofByte stream.trees

example : legacyPrefix (plainSource ++ "; next") =
    .ok (plainLoop, [punctAt 50 ';', wordAt 52 56 "next"]) := by cbv

example : Frontend.parseExpr "'done: for _ in r#λ {}" =
    .ok (.forPattern ⟨0, 23⟩ (some ⟨⟨⟨0, 1⟩, ⟨1, 5⟩, "done"⟩, ⟨5, 6⟩⟩)
      ⟨7, 10⟩ (.wildcard ⟨11, 12⟩) ⟨13, 15⟩ (pathAt 16 20 "λ" true)
      ⟨21, 22⟩ ⟨22, 23⟩ (.mk ⟨21, 23⟩ [] none)) := by cbv

private def issue (text : String) : Option (Phase × ErrorCode × Span) :=
  match Frontend.parseExpr text with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : issue "for x in &&mut ; {}" = some (.parse, .expected, ⟨15, 16⟩) := by cbv
example : issue "for x in values" = some (.parse, .expected, ⟨15, 15⟩) := by cbv
example : issue "for x in values [()]" = some (.parse, .expected, ⟨16, 20⟩) := by cbv
-- The only brace is an operand here, so a body is still required at EOF.
example : issue "for x in & {}" = some (.parse, .expected, ⟨13, 13⟩) := by cbv
example : issue "for x in y {let _=&x}" = some (.parse, .expected, ⟨20, 20⟩) := by cbv
example : issue "'_: for x in y {}" = some (.parse, .expected, ⟨0, 2⟩) := by cbv
example : issue "'static: for x in y {}" = some (.parse, .expected, ⟨0, 7⟩) := by cbv
example : issue "for x in y {};" = some (.parse, .trailingInput, ⟨13, 14⟩) := by cbv

#print axioms forLoopAtomPrefix_iff
#print axioms legacyForLoopPrefix_iff
#print axioms parseExprTreesFor_iff

end Silmaril.Languages.Rust.Grammar
