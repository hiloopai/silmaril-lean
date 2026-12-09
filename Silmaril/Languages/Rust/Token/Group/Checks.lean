module

meta import Lean.Elab.Tactic.Cbv
import Init.Data.String.Lemmas.TakeDrop
import Silmaril.Languages.Rust.Token.Group.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Token.Defs
meta import Silmaril.Languages.Rust.Token.Group
meta import Silmaril.Languages.Rust.Token.Group.Defs
meta import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

private def openSource := "({/** ] */ &'a r#\"}\"#"

private def scanSourceDelimiters (source : String) : Option (Option (List Delimiter)) :=
  (lex source).toOption.map fun raw => scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) []

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def issue (source : String) : Option (Phase × ErrorCode × Span × Option Span) :=
  match grouped source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

-- Only the two physical opens and closes participate in this scan.
example : scanSourceDelimiters (openSource ++ "})") = some (some []) := by cbv

-- The grouped stream also contains the synthetic bracket group and split lifetime.
example : (grouped (openSource ++ "})")).toOption.map TokenStream.trees =
    some [.group .paren ⟨0, 1⟩ ⟨22, 23⟩ [.group .brace ⟨1, 2⟩ ⟨21, 22⟩
      [.leaf ⟨2, 10⟩ (.punct '#' .alone),
       .group .bracket ⟨2, 10⟩ ⟨2, 10⟩
         [.leaf ⟨2, 10⟩ (.word "doc"), .leaf ⟨2, 10⟩ (.punct '=' .alone),
          .leaf ⟨2, 10⟩ (.literal .string "\" ] \"")],
       .leaf ⟨11, 12⟩ (.punct '&' .alone), .leaf ⟨12, 13⟩ (.punct '\'' .joint),
       .leaf ⟨13, 14⟩ (.word "a"), .leaf ⟨15, 21⟩ (.literal .rawString "r#\"}\"#")]]] := by
  have name : ("'a".drop 1).toString = "a" := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    decide
  cbv
  rw [name]

example : (scanSourceDelimiters (openSource ++ "])"), issue (openSource ++ "])")) =
    (some none, some (.group, .mismatchedClose, ⟨21, 22⟩, some ⟨1, 2⟩)) := by cbv

example : (scanSourceDelimiters openSource, issue openSource) =
    (some (some [.brace, .paren]), some (.group, .unclosedGroup, ⟨21, 21⟩, some ⟨1, 2⟩)) := by cbv

section LiteralLeaves

/-- info: 'Silmaril.Languages.Rust.group_literalLeaves_sublist' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms group_literalLeaves_sublist

/-- info: 'Silmaril.Languages.Rust.group_literalLeaves_eq_of_no_doc_comments' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms group_literalLeaves_eq_of_no_doc_comments

example {raw : RawStream} {stream : TokenStream} (h : group raw = .ok stream) :
    (raw.lexemes.filterMap Lexeme.literalLeaf?).Sublist (TokenTree.literalLeavesIn stream.trees) :=
  group_literalLeaves_sublist h

example {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) (noDocs : .docComment ∉ raw.lexemes.map Lexeme.kind) :
    TokenTree.literalLeavesIn stream.trees = raw.lexemes.filterMap Lexeme.literalLeaf? :=
  group_literalLeaves_eq_of_no_doc_comments h noDocs

private def literalProjections (source : String) : Except Diagnostic
    (List (Span × Leaf) × List (Span × Leaf)) := do
  let raw ← lex source
  let stream ← group raw
  return (raw.lexemes.filterMap Lexeme.literalLeaf?, TokenTree.literalLeavesIn stream.trees)

example :
    let literals : List (Span × Leaf) := [
      (⟨1, 3⟩, .decimal "42"), (⟨11, 15⟩, .literal .hexadecimal "0xff"),
      (⟨20, 23⟩, .literal .string "\"d\""), (⟨25, 32⟩, .literal .rawString "r#\"é\"#")]
    literalProjections "(42 /*x*/ [0xff &'a \"d\"] r#\"é\"#)" = .ok (literals, literals) := by cbv

-- The generated outer string and the physical string share a spelling and kind.
example : literalProjections "(42 /**d*/ [0xff &'a \"d\" /*!e*/] r#\"é\"#)" = .ok ([
      (⟨1, 3⟩, .decimal "42"), (⟨12, 16⟩, .literal .hexadecimal "0xff"),
      (⟨21, 24⟩, .literal .string "\"d\""), (⟨33, 40⟩, .literal .rawString "r#\"é\"#")], [
      (⟨1, 3⟩, .decimal "42"), (⟨4, 10⟩, .literal .string "\"d\""),
      (⟨12, 16⟩, .literal .hexadecimal "0xff"), (⟨21, 24⟩, .literal .string "\"d\""),
      (⟨25, 31⟩, .literal .string "\"e\""), (⟨33, 40⟩, .literal .rawString "r#\"é\"#")]) := by cbv

end LiteralLeaves

section Correspondence

private def fixture := "\uFEFF#!/bin/sh\n// skip\n(/*x*/&&'r#lt [r#name,42,0xffu8] {+ +})"

private def fixtureTrees : List TokenTree :=
  [.group .paren ⟨21, 22⟩ ⟨59, 60⟩
    [.leaf ⟨27, 28⟩ (.punct '&' .joint), .leaf ⟨28, 29⟩ (.punct '&' .alone),
      .leaf ⟨29, 30⟩ (.punct '\'' .joint), .leaf ⟨30, 34⟩ (.word "r#lt"),
      .group .bracket ⟨35, 36⟩ ⟨52, 53⟩
        [.leaf ⟨36, 42⟩ (.word "r#name"), .leaf ⟨42, 43⟩ (.punct ',' .alone),
          .leaf ⟨43, 45⟩ (.decimal "42"), .leaf ⟨45, 46⟩ (.punct ',' .alone),
          .leaf ⟨46, 52⟩ (.literal (.suffixedInteger .hexadecimal "u8") "0xffu8")],
      .group .brace ⟨54, 55⟩ ⟨58, 59⟩
        [.leaf ⟨55, 56⟩ (.punct '+' .alone), .leaf ⟨57, 58⟩ (.punct '+' .alone)]]]

private theorem fixtureGroups : (grouped fixture).map TokenStream.trees = .ok fixtureTrees := by
  have name : ("'r#lt".drop 1).toString = "r#lt" := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    decide
  cbv
  rw [name]

example {raw : RawStream} (scanned : lex fixture = .ok raw) :
    Grouping.Run raw.eofByte raw.lexemes [] [] (.ok fixtureTrees) := by
  apply (group_result_iff raw _).mp
  simpa [grouped, scanned, Except.bind] using fixtureGroups

private def docTrees (span : Span) (inner : Bool) (quoted : String) : List TokenTree :=
  [.leaf span (.punct '#' .alone)] ++ (if inner then [.leaf span (.punct '!' .alone)] else []) ++
    [.group .bracket span span [.leaf span (.word "doc"), .leaf span (.punct '=' .alone),
      .leaf span (.literal .string quoted)]]

example : (grouped "(//! α\r\n/// β\n/*!a\r\nb*/ /**z\t\"\\*/)").map TokenStream.trees =
    .ok [.group .paren ⟨0, 1⟩ ⟨35, 36⟩
      (docTrees ⟨1, 7⟩ true "\" α\"" ++ docTrees ⟨9, 15⟩ false "\" β\"" ++
       docTrees ⟨16, 25⟩ true "\"a\\nb\"" ++ docTrees ⟨26, 35⟩ false "\"z\\t\\\"\\\\\"")] := by cbv

example : issue "/** ) */ ){" = some (.group, .unexpectedClose, ⟨9, 10⟩, none) := by cbv

-- The adjacent ampersand and lifetime do not satisfy raw punctuation adjacency.
example : Grouping.Run 5 [⟨⟨0, 1⟩, .openDelim .paren, "("⟩,
    ⟨⟨1, 2⟩, .punct '&', "&"⟩, ⟨⟨2, 4⟩, .lifetime, "'a"⟩,
    ⟨⟨4, 5⟩, .closeDelim .paren, ")"⟩] [] []
    (.ok [.group .paren ⟨0, 1⟩ ⟨4, 5⟩ [.leaf ⟨1, 2⟩ (.punct '&' .alone),
      .leaf ⟨2, 3⟩ (.punct '\'' .joint), .leaf ⟨3, 4⟩ (.word ("'a".drop 1).toString)]]) :=
  .opening (.project (.alone (by intro h; cases h)) (.project .lifetime (.closing .done)))

example : Grouping.Run 4 [⟨⟨0, 1⟩, .openDelim .paren, "("⟩,
    ⟨⟨1, 2⟩, .word false, "a"⟩, ⟨⟨2, 3⟩, .closeDelim .bracket, "]"⟩,
    ⟨⟨3, 4⟩, .closeDelim .paren, ")"⟩] [] []
    (.error ⟨.group, .mismatchedClose, ⟨2, 3⟩, some ⟨0, 1⟩, "mismatched closing delimiter"⟩) :=
  .opening (.project .word (.mismatch (by decide)))

/-- info: 'Silmaril.Languages.Rust.group_result_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms group_result_iff

end Correspondence

end Silmaril.Languages.Rust
