module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.ForLoop.Range.Thms
import all Silmaril.Languages.Rust.Grammar.ForLoop.Range.Parser
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Opt-in range for headers, bodies, and unchanged expression boundaries -/

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def wordAt (start stop : Nat) (spelling : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word spelling)

private def punctAt (start : Nat) (ch : Char) (spacing := Spacing.alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def unitAt (start : Nat) : TokenTree :=
  .group .paren ⟨start, start + 1⟩ ⟨start + 1, start + 2⟩ []

private def decimalAt (start : Nat) (digit : String) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.decimal digit)

private def inclusiveTokens : List TokenTree :=
  [decimalAt 9 "0", punctAt 10 '.' .joint, punctAt 11 '.' .joint, punctAt 12 '=', decimalAt 13 "2"]

private def inclusiveRange : RangeExpr :=
  ⟨some (.natLit ⟨9, 10⟩ "0"), ⟨.inclusive, ⟨10, 11⟩, ⟨12, 13⟩, some ⟨11, 12⟩, .alone⟩,
    some (.natLit ⟨13, 14⟩ "2")⟩

private theorem inclusiveDerives : RangeExprPrefix inclusiveTokens inclusiveRange [] :=
  .range .decimal .inclusive .decimal (fun _ => rfl) .eof

private def firstTokens : List TokenTree :=
  [wordAt 16 19 "let", wordAt 20 21 "_", punctAt 21 '=', unitAt 22, punctAt 24 ';']

private def firstEntry : LetBodyEntry :=
  ⟨.wildcard ⟨20, 21⟩, .letPattern ⟨16, 25⟩ ⟨16, 19⟩ (.wildcard ⟨20, 21⟩)
    ⟨21, 22⟩ (.unit ⟨22, 24⟩) ⟨24, 25⟩, 0, 1⟩

private theorem firstDerives (suffix : List TokenTree) :
    LetBodyDeclaration 40 (firstTokens ++ suffix) firstEntry suffix := by
  refine .statement .wildcard (.omitted ?_) (.equals ?_) .unit .wildcard
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

private def secondTokens : List TokenTree :=
  [wordAt 26 29 "let", wordAt 30 31 "x", punctAt 31 '=' .joint, punctAt 32 '&',
    unitAt 33, punctAt 35 ';']

private def secondName : Ident := ⟨⟨30, 31⟩, "x", false⟩

private def secondEntry : LetBodyEntry :=
  ⟨.ident secondName, .letBind ⟨26, 36⟩ ⟨⟨30, 31⟩, secondName, .immutable⟩ none
    (.borrow ⟨32, 35⟩ .immutable (.unit ⟨33, 35⟩)), 0, 2⟩

private theorem secondDerives (suffix : List TokenTree) :
    LetBodyDeclaration 40 (secondTokens ++ suffix) secondEntry suffix := by
  refine .statement
    (.ident (.plain (by decide) (by decide) (by decide) (by decide)) ?_ ?_)
    (.omitted ?_) (.equals ?_) (.shared .unit) (.named (.ident _))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · intro fields
    cases fields
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

private def children : List TokenTree :=
  firstTokens ++ (secondTokens ++ [unitAt 37, punctAt 39 ';'])

private theorem bodyDerives :
    InitializedLetBodyWithTail 40 children [firstEntry, secondEntry]
      (.terminated (.unit ⟨37, 39⟩) 1 ⟨39, 40⟩) :=
  .cons (firstDerives _) (.cons (secondDerives _)
    (.finish (.terminated (spacing := .alone) .unit)))

private def bodyGroup : TokenTree := .group .brace ⟨15, 16⟩ ⟨40, 41⟩ children

private def loopTokens : List TokenTree :=
  [wordAt 0 3 "for", wordAt 4 5 "_", wordAt 6 8 "in"] ++ inclusiveTokens ++ [bodyGroup]

private def header : RangeForHeader := ⟨⟨0, 3⟩, .wildcard ⟨4, 5⟩, ⟨6, 8⟩, inclusiveRange, none⟩

private def whole : RangeForLoop :=
  ⟨header, ⟨15, 16⟩, ⟨40, 41⟩,
    .mk ⟨15, 41⟩ [firstEntry.statement, secondEntry.statement, .exprSemi ⟨37, 40⟩ (.unit ⟨37, 39⟩)] none⟩

private theorem headerDerives (suffix : List TokenTree) :
    RangeForHeaderPrefix (loopTokens ++ suffix) header (bodyGroup :: suffix) :=
  .header .plain (.head .wildcard) (.beforeBrace inclusiveDerives)

private theorem loopDerives (suffix : List TokenTree) :
    RangeForPrefix (loopTokens ++ suffix) whole suffix 7 :=
  .loop (headerDerives suffix) bodyDerives

example (suffix : List TokenTree) (eof : Nat) :
    parseRangeForHeaderPrefix 3 eof (loopTokens ++ suffix) = .ok (header, bodyGroup :: suffix) :=
  (parseRangeForHeaderPrefix_iff (headerDerives suffix) (by decide)).mpr ⟨rfl, rfl⟩

example (suffix : List TokenTree) (eof : Nat) :
    parseRangeForPrefix 7 eof (loopTokens ++ suffix) = .ok (whole, suffix) :=
  (parseRangeForPrefix_iff (loopDerives suffix) (by decide)).mpr ⟨rfl, rfl⟩

example : header.span = ⟨0, 14⟩ ∧ inclusiveRange.span = ⟨9, 14⟩ ∧ whole.span = ⟨0, 41⟩ :=
  ⟨rfl, rfl, rfl⟩

private def source : String := "for _ in 0..=2 {let _=(); let x=&(); ();}; next"
private def suffix : List TokenTree := [punctAt 41 ';', wordAt 43 47 "next"]

private def parseSource (fuel : Nat) (source : String) : Except Diagnostic (RangeForLoop × List TokenTree) := do
  let stream ← (lex source).bind group
  parseRangeForPrefix fuel stream.eofByte stream.trees

example : (lex source).bind group = .ok ⟨.rust2024V1, 47, loopTokens ++ suffix⟩ := by cbv
example : parseSource 7 source = .ok (whole, suffix) := by cbv

example : parseRangeForHeaderPrefix 2 47 (loopTokens ++ suffix) =
    .error ⟨.parse, .unsupported, ⟨9, 10⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : parseSource 6 source =
    .error ⟨.parse, .unsupported, ⟨33, 35⟩, none, "parser recursion budget exhausted"⟩ := by cbv

private def parseHeaderSource (source : String) : Except Diagnostic (RangeForHeader × List TokenTree) := do
  let stream ← (lex source).bind group
  parseRangeForHeaderPrefix 3 stream.eofByte stream.trees

-- The header leaves the original children even if their body has a missing semicolon.
example : parseHeaderSource "for _ in 0..=2 {let _=()}" =
    .ok (header, [.group .brace ⟨15, 16⟩ ⟨24, 25⟩
      [wordAt 16 19 "let", wordAt 20 21 "_", punctAt 21 '=', unitAt 22]]) := by cbv

private def openUpperRange : RangeExpr :=
  ⟨some (.natLit ⟨16, 17⟩ "1"), ⟨.exclusive, ⟨17, 18⟩, ⟨18, 19⟩, none, .alone⟩, none⟩

private def openUpperHeader : RangeForHeader :=
  ⟨⟨0, 3⟩, .mutIdent ⟨4, 7⟩ ⟨⟨8, 12⟩, "λ", true⟩, ⟨13, 15⟩, openUpperRange, none⟩

example : parseSource 6 "for mut r#λ in 1.. {let _=(); ()}" =
    .ok (⟨openUpperHeader, ⟨20, 21⟩, ⟨33, 34⟩,
      .mk ⟨20, 34⟩ [.letPattern ⟨21, 30⟩ ⟨21, 24⟩ (.wildcard ⟨25, 26⟩) ⟨26, 27⟩
        (.unit ⟨27, 29⟩) ⟨29, 30⟩] (some (.unit ⟨31, 33⟩))⟩, []) := by cbv

example : parseSource 3 "for _ in ..2 {}" =
    .ok (⟨⟨⟨0, 3⟩, .wildcard ⟨4, 5⟩, ⟨6, 8⟩,
        ⟨none, ⟨.exclusive, ⟨9, 10⟩, ⟨10, 11⟩, none, .alone⟩, some (.natLit ⟨11, 12⟩ "2")⟩, none⟩,
      ⟨13, 14⟩, ⟨14, 15⟩, .mk ⟨13, 15⟩ [] none⟩, []) := by cbv

private def rawLabel : LoopLabel := ⟨⟨⟨0, 1⟩, ⟨1, 5⟩, "r#λ"⟩, ⟨5, 6⟩⟩

private def labeledRange : RangeExpr :=
  ⟨some (.natLit ⟨16, 17⟩ "0"), ⟨.inclusive, ⟨17, 18⟩, ⟨19, 20⟩, some ⟨18, 19⟩, .alone⟩,
    some (.natLit ⟨20, 21⟩ "2")⟩

private def labeledHeader : RangeForHeader :=
  ⟨⟨7, 10⟩, .wildcard ⟨11, 12⟩, ⟨13, 15⟩, labeledRange, some rawLabel⟩

private def labeledEntry : LetBodyEntry :=
  ⟨.wildcard ⟨27, 28⟩, .letPattern ⟨23, 32⟩ ⟨23, 26⟩ (.wildcard ⟨27, 28⟩)
    ⟨28, 29⟩ (.unit ⟨29, 31⟩) ⟨31, 32⟩, 0, 1⟩

private def labeledChildren : List TokenTree :=
  [wordAt 23 26 "let", wordAt 27 28 "_", punctAt 28 '=', unitAt 29, punctAt 31 ';', unitAt 33]

private def labeledGroup : TokenTree := .group .brace ⟨22, 23⟩ ⟨35, 36⟩ labeledChildren

private def labeledTokens : List TokenTree :=
  [punctAt 0 '\'' .joint, wordAt 1 5 "r#λ", punctAt 5 ':', wordAt 7 10 "for", wordAt 11 12 "_",
    wordAt 13 15 "in", decimalAt 16 "0", punctAt 17 '.' .joint, punctAt 18 '.' .joint,
    punctAt 19 '=', decimalAt 20 "2", labeledGroup]

private def labeledWhole : RangeForLoop :=
  ⟨labeledHeader, ⟨22, 23⟩, ⟨35, 36⟩, .mk ⟨22, 36⟩ [labeledEntry.statement] (some (.unit ⟨33, 35⟩))⟩

private theorem labeledHeaderDerives (suffix : List TokenTree) :
    RangeForHeaderPrefix (labeledTokens ++ suffix) labeledHeader (labeledGroup :: suffix) :=
  .header (.labeled ⟨⟨⟨1, 5⟩, "λ", true⟩,
    .raw (spelling := "r#λ") (by decide) (by decide) (by decide) (by decide), by decide⟩)
    (.head .wildcard) (.beforeBrace (.range .decimal .inclusive .decimal (fun _ => rfl) .eof))

private theorem labeledLoopDerives (suffix : List TokenTree) :
    RangeForPrefix (labeledTokens ++ suffix) labeledWhole suffix 6 := by
  refine .loop (entries := [labeledEntry]) (ending := .tail (.unit ⟨33, 35⟩) 1)
    (labeledHeaderDerives suffix) (.cons ?_ (.finish (.tail (.unit (openSpan := ⟨33, 34⟩)
      (closeSpan := ⟨34, 35⟩)))))
  refine .statement .wildcard (.omitted ?_) (.equals ?_) .unit .wildcard
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

example (suffix : List TokenTree) (eof : Nat) :
    parseRangeForHeaderPrefix 3 eof (labeledTokens ++ suffix) =
      .ok (labeledHeader, labeledGroup :: suffix) :=
  (parseRangeForHeaderPrefix_iff (labeledHeaderDerives suffix) (by decide)).mpr ⟨rfl, rfl⟩

example (suffix : List TokenTree) (eof : Nat) :
    parseRangeForPrefix 6 eof (labeledTokens ++ suffix) = .ok (labeledWhole, suffix) :=
  (parseRangeForPrefix_iff (labeledLoopDerives suffix) (by decide)).mpr ⟨rfl, rfl⟩

example : labeledHeader.span = ⟨0, 21⟩ ∧ labeledRange.span = ⟨16, 21⟩ ∧
    labeledWhole.span = ⟨0, 36⟩ := ⟨rfl, rfl, rfl⟩

private def labeledSource : String := "'r#λ: for _ in 0..=2 {let _=(); ()}; next"
private def labeledSuffix : List TokenTree := [punctAt 36 ';', wordAt 38 42 "next"]

example : (lex labeledSource).bind group = .ok ⟨.rust2024V1, 42, labeledTokens ++ labeledSuffix⟩ := by cbv
example : parseHeaderSource labeledSource = .ok (labeledHeader, labeledGroup :: labeledSuffix) := by cbv
example : parseSource 6 labeledSource = .ok (labeledWhole, labeledSuffix) := by cbv

example : parseSource 3 "'out: for _ in ..2 {}" =
    .ok (⟨⟨⟨6, 9⟩, .wildcard ⟨10, 11⟩, ⟨12, 14⟩,
        ⟨none, ⟨.exclusive, ⟨15, 16⟩, ⟨16, 17⟩, none, .alone⟩, some (.natLit ⟨17, 18⟩ "2")⟩,
        some ⟨⟨⟨0, 1⟩, ⟨1, 4⟩, "out"⟩, ⟨4, 5⟩⟩⟩,
      ⟨19, 20⟩, ⟨20, 21⟩, .mk ⟨19, 21⟩ [] none⟩, []) := by cbv

private def issue {α : Type} (parsed : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match parsed with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : issue (parseSource 16 "for _ in 0..= {}") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseSource 16 "for _ in 0..2 [] {}") = some (.parse, .expected, ⟨14, 16⟩) := by cbv
example : issue (parseSource 16 "for _ in 0..2") = some (.parse, .expected, ⟨13, 13⟩) := by cbv
example : issue (parseSource 16 "for _ in lo..2 {}") = some (.parse, .unsupported, ⟨9, 14⟩) := by cbv
example : issue (parseSource 16 "for _ in 0..(1..2) {}") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (parseSource 16 "for _ in 0...2 {}") = some (.parse, .unsupported, ⟨10, 13⟩) := by cbv
example : issue (parseSource 16 "for _ in 0..2; {}") = some (.parse, .expected, ⟨13, 14⟩) := by cbv

example : issue (parseSource 16 "'_: for _ in 0..2 {}") = some (.parse, .expected, ⟨0, 2⟩) := by cbv
example : issue (parseSource 16 "'static: for _ in 0..2 {}") = some (.parse, .expected, ⟨0, 7⟩) := by cbv
example : issue (parseSource 16 "'out:: for _ in 0..2 {}") = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue (parseSource 16 "'out for _ in 0..2 {}") = some (.parse, .expected, ⟨5, 8⟩) := by cbv
example : issue (parseSource 16 "'out: loop {}") = some (.parse, .expected, ⟨6, 10⟩) := by cbv
example : issue (parseSource 16 "'out: for _ in 0..= {}") = some (.parse, .expected, ⟨20, 20⟩) := by cbv
example : issue (parseSource 16 "'out: for _ in 0..2 [] {}") = some (.parse, .expected, ⟨20, 22⟩) := by cbv
example : issue (parseSource 16 "'out: for _ in 0..2") = some (.parse, .expected, ⟨19, 19⟩) := by cbv
example : issue (parseSource 16 "'out: for _ in lo..2 {}") = some (.parse, .unsupported, ⟨15, 20⟩) := by cbv
example : issue (parseSource 16 "'out: for _ in 0..2 {let _=()}") = some (.parse, .expected, ⟨29, 29⟩) := by cbv

-- The range selection is confined to the isolated iterator. The block
-- and both established expression entries keep their previous boundaries.
example : issue (parseSource 16 "for _ in 0..2 {let _=0..1;}") =
    some (.parse, .expected, ⟨22, 23⟩) := by cbv
example : issue (parseSource 16 "'out: for _ in 0..2 {let _=0..1;}") =
    some (.parse, .expected, ⟨28, 29⟩) := by cbv
example : issue (parseSource 16 "for _ in 0..2 {let _=()}") =
    some (.parse, .expected, ⟨23, 23⟩) := by cbv
example : issue (Frontend.parseExpr "for _ in 0..2 {}") = some (.parse, .expected, ⟨10, 11⟩) := by cbv
example : issue (Frontend.parseExpr "'out: for _ in 0..2 {}") = some (.parse, .expected, ⟨16, 17⟩) := by cbv

example : Frontend.parseExpr "'out: for x in xs {}" =
    .ok (.forExpr ⟨0, 20⟩ (some ⟨⟨⟨0, 1⟩, ⟨1, 4⟩, "out"⟩, ⟨4, 5⟩⟩) ⟨6, 9⟩
      ⟨⟨10, 11⟩, "x", false⟩ ⟨12, 14⟩ (.path ⟨15, 17⟩ ⟨⟨15, 17⟩, "xs", false⟩ [])
      ⟨18, 19⟩ ⟨19, 20⟩ (.mk ⟨18, 20⟩ [] none)) := by cbv

private def ordinaryRange (source : String) : Except Diagnostic (RangeEnabledExpr × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.expressionPrefix .ranges 16 stream.eofByte stream.trees

example : issue (ordinaryRange "0..2 {}") = some (.parse, .expected, ⟨5, 7⟩) := by cbv

private def originalRange (source : String) : Except Diagnostic (RangeExpr × List TokenTree) := do
  let stream ← (lex source).bind group
  parseRangeExprPrefix stream.eofByte stream.trees

example : issue (originalRange "0..2 {}") = some (.parse, .expected, ⟨5, 7⟩) := by cbv

#print axioms parseRangeForHeaderPrefix_iff
#print axioms parseRangeForPrefix_iff

end Silmaril.Languages.Rust.Grammar
