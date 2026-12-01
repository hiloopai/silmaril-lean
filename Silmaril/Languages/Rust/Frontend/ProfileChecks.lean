module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import Init.Data.String.Lemmas.TakeDrop
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-!
# Rust 1.85.0, Edition 2024 profile checks

The pinned [Reference weak keywords](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/keywords.md#weak-keywords)
are `macro_rules`, `union`, `safe`, `raw`, and `'static`. The same list
has a 2015-only entry for `dyn`, which is strict in Edition 2024.
The release's [compiler symbol table](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_span/src/symbol.rs)
also lists compiler-only contextual words, two lifetime keywords, and
internal special symbols. Its [proc-macro bridge](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_expand/src/proc_macro_server.rs)
exports words as identifiers and splits source lifetimes into joint apostrophes
and identifiers. The fixtures below check this profile's own UTF-8 byte spans.
-/

namespace Silmaril.Languages.Rust.Frontend

open Grammar
set_option maxRecDepth 4096

private def referenceWeakWords := ["macro_rules", "union", "safe", "raw"]
private def compilerOnlyWeakWords := ["auto", "builtin", "catch", "default", "reuse", "yeet"]

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← grouped source
  parseItemPrefix stream.eofByte stream.trees

private def issue {α : Type} (result : Except Diagnostic α) :
    Option (Phase × ErrorCode × Span × Option Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

private def wordAndSibling (name : String) (raw : Bool) : Bool :=
  let spelling := if raw then "r#" ++ name else name
  let stop := 7 + spelling.utf8ByteSize
  let wordSpan : Span := ⟨7, stop⟩
  let source := "/*λ*/ " ++ spelling ++ " ;"
  match do
      let tokens ← lex source
      let stream ← group tokens
      let parsed ← Parser.identPrefix stream.eofByte stream.trees
      return (tokens, stream, parsed) with
  | .ok (tokens, stream, (ident, [.leaf sibling (.punct ';' .alone)])) =>
    decide (tokens.lexemes[2]? = some ⟨wordSpan, .word raw, spelling⟩ ∧
      stream.profile = .rust2024V1 ∧ stream.eofByte = stop + 2 ∧
      ident = ⟨wordSpan, name, raw⟩ ∧ sibling = ⟨stop + 1, stop + 2⟩)
  | _ => false

-- Compare whole words. The additional spellings exercise XID continuation
-- after a strict or weak word, including a combining mark.
example : (referenceWeakWords ++ compilerOnlyWeakWords ++ ["dynamic", "unionλ", "raẃ"]).all
    (fun word => !isRust2024Reserved word && wordAndSibling word false && wordAndSibling word true)
    = true := by cbv

example : isRust2024Reserved "dyn" = true := rfl
example : issue ((grouped "/*λ*/ dyn ;").bind fun s => Parser.identPrefix s.eofByte s.trees) =
    some (.parse, .expected, ⟨7, 10⟩, none) := by cbv
example : wordAndSibling "dyn" true = true := by cbv

-- An invocation can use the same spelling as the definition introducer.
example : itemPrefix "/*λ*/ macro_rules!{} r#macro_rules!{}" = .ok
    (⟨⟨[], none⟩, .macroItem ⟨⟨⟨7, 21⟩, ⟨⟨7, 18⟩, none, ⟨⟨7, 18⟩, "macro_rules"⟩, []⟩,
      ⟨18, 19⟩, ⟨.brace, ⟨19, 20⟩, ⟨20, 21⟩, []⟩⟩, none⟩⟩,
      [.leaf ⟨22, 35⟩ (.word "r#macro_rules"), .leaf ⟨35, 36⟩ (.punct '!' .alone),
       .group .brace ⟨36, 37⟩ ⟨37, 38⟩ []]) := by cbv

private def namedMacro (text : String) (raw : Bool) : Bool :=
  let spelling := if raw then "r#" ++ text else text
  match itemPrefix ("macro_rules! " ++ spelling ++ " {}") with
  | .ok (⟨_, .macroRulesItem item⟩, []) =>
    decide (item.name = ⟨⟨13, 13 + spelling.utf8ByteSize⟩, text, raw⟩)
  | _ => false

example : (["ordinary"] ++ referenceWeakWords).all (fun word => namedMacro word false) = true := by cbv
example : ["ordinary", "dyn", "gen", "macro_rules"].all (fun word => namedMacro word true) = true := by cbv

private def itemError (source : String) : Option (Span × String) :=
  match itemPrefix source with
  | .ok _ => none
  | .error d => some (d.span, d.message)

-- A word commits to the definition even when the identifier parser rejects it.
example : itemError "macro_rules! dyn {}" = some (⟨13, 16⟩, "expected identifier") := by cbv
example : itemError "macro_rules! gen {}" = some (⟨13, 16⟩, "expected identifier") := by cbv
example : itemError "macro_rules! _ {}" = some (⟨13, 14⟩, "expected identifier") := by cbv
example : itemError "macro_rules! m /*λ*/" =
    some (⟨21, 21⟩, "expected macro_rules definition delimiter group") := by cbv
example : itemError "macro_rules! m! {}" =
    some (⟨14, 15⟩, "expected macro_rules definition delimiter group") := by cbv

-- With no word after the bang, or with a raw or path-qualified introducer,
-- the item dispatcher uses the invocation parser.
example : itemError "macro_rules! /*λ*/" =
    some (⟨19, 19⟩, "expected macro invocation delimiter group") := by cbv
example : itemError "macro_rules! 42 {}" =
    some (⟨13, 15⟩, "expected macro invocation delimiter group") := by cbv
example : itemError "macro_rules m {}" = some (⟨12, 13⟩, "expected macro invocation bang") := by cbv
example : itemError "macro_rules!= m {}" = some (⟨11, 13⟩, "expected macro invocation bang") := by cbv
example : itemError "r#macro_rules! m {}" =
    some (⟨15, 16⟩, "expected macro invocation delimiter group") := by cbv
example : itemError "::macro_rules! m {}" =
    some (⟨15, 16⟩, "expected macro invocation delimiter group") := by cbv
example : itemError "scope::macro_rules! m {}" =
    some (⟨20, 21⟩, "expected macro invocation delimiter group") := by cbv

example : ["r#macro_rules!{}", "::macro_rules!{}", "scope::macro_rules!{}"].all
    (fun source => match itemPrefix source with
      | .ok (⟨_, .macroItem _⟩, []) => true
      | _ => false) = true := by cbv

example : issue (parseFile "macro_rules! m {}") = some (.parse, .expected, ⟨0, 11⟩, none) := by cbv

private def externSource := "/*λ*/ unsafe extern \"C\" { safe fn f(); safe static X: u8; } next!{}"

example : (match itemPrefix externSource with
    | .ok (⟨_, .externBlock ⟨span, _, _, _, _, _, [.declaration foreignFn, .declaration foreignStatic], []⟩⟩, siblings) =>
      some (span, foreignFn.safety, foreignStatic.safety, siblings)
    | _ => none) =
    some (⟨7, 60⟩, some (.safe ⟨27, 31⟩), some (.safe ⟨40, 44⟩),
      [.leaf ⟨61, 65⟩ (.word "next"), .leaf ⟨65, 66⟩ (.punct '!' .alone),
       .group .brace ⟨66, 67⟩ ⟨67, 68⟩ []]) := by cbv

example : issue (parseFile externSource) =
    some (.parse, .expected, ⟨7, 13⟩, none) := by cbv

example : parseExpr "/*λ*/ &raw" =
    .ok (.borrow ⟨7, 11⟩ .immutable (.path ⟨8, 11⟩ ⟨⟨8, 11⟩, "raw", false⟩ [])) := by cbv
example : parseExpr "/*λ*/ &r#raw" =
    .ok (.borrow ⟨7, 13⟩ .immutable (.path ⟨8, 13⟩ ⟨⟨8, 13⟩, "raw", true⟩ [])) := by cbv

-- Special source spellings can survive inside opaque macro input. In the
-- Reference, 'static is a lifetime keyword, '_ a placeholder lifetime, _
-- a special identifier form, and $crate a macro metavariable.
example : (grouped "/*λ*/ sink!{'static '_ 'r#static _ $crate} next!{}").map TokenStream.trees = .ok
    [.leaf ⟨7, 11⟩ (.word "sink"), .leaf ⟨11, 12⟩ (.punct '!' .alone),
     .group .brace ⟨12, 13⟩ ⟨42, 43⟩
       [.leaf ⟨13, 14⟩ (.punct '\'' .joint), .leaf ⟨14, 20⟩ (.word "static"),
        .leaf ⟨21, 22⟩ (.punct '\'' .joint), .leaf ⟨22, 23⟩ (.word "_"),
        .leaf ⟨24, 25⟩ (.punct '\'' .joint), .leaf ⟨25, 33⟩ (.word "r#static"),
        .leaf ⟨34, 35⟩ (.word "_"), .leaf ⟨36, 37⟩ (.punct '$' .alone),
        .leaf ⟨37, 42⟩ (.word "crate")],
     .leaf ⟨44, 48⟩ (.word "next"), .leaf ⟨48, 49⟩ (.punct '!' .alone),
     .group .brace ⟨49, 50⟩ ⟨50, 51⟩ []] := by
  have staticName : ("'static".drop 1).toString = "static" := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    decide
  have placeholderName : ("'_".drop 1).toString = "_" := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    decide
  have rawStaticName : ("'r#static".drop 1).toString = "r#static" := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    decide
  cbv
  rw [staticName, placeholderName, rawStaticName]

-- U+11380 entered XID_Start in Unicode 16. The two Hangul spellings remain
-- distinct type parameters here. Rustc NFC-normalizes them to one name.
example : (match itemPrefix "/*λ*/ fn γ<𑎀, 가, 가>() {} next!{}" with
    | .ok (⟨_, .fnItem fnItem⟩, siblings) => some (fnItem.span, fnItem.typeParams, siblings)
    | _ => none) =
    some (⟨7, 36⟩, [⟨⟨13, 17⟩, "𑎀", false⟩, ⟨⟨19, 22⟩, "가", false⟩,
      ⟨⟨24, 30⟩, "가", false⟩],
      [.leaf ⟨37, 41⟩ (.word "next"), .leaf ⟨41, 42⟩ (.punct '!' .alone),
       .group .brace ⟨42, 43⟩ ⟨43, 44⟩ []]) := by cbv
example : issue (itemPrefix "/*λ*/ fn γ<가, r#가>() {}") =
    some (.parse, .expected, ⟨18, 23⟩, none) := by cbv
example : issue (itemPrefix ("/*λ*/ fn γ<" ++ String.singleton (Char.ofNat 0x301) ++ "a>() {}")) =
    some (.lex, .unsupported, ⟨13, 15⟩, none) := by cbv

-- The profile follows the Reference's joiner exclusion. Rustc 1.85.0
-- accepts these joiners inside identifier bodies.
example : issue (itemPrefix ("/*λ*/ fn γ<𑎀" ++ String.singleton (Char.ofNat 0x200d) ++ "λ>() {}")) =
    some (.lex, .unsupported, ⟨17, 20⟩, none) := by cbv
example : issue (itemPrefix ("/*λ*/ fn γ<r#𑎀" ++ String.singleton (Char.ofNat 0x200c) ++ "λ>() {}")) =
    some (.lex, .unsupported, ⟨19, 22⟩, none) := by cbv

-- Whitespace separates a guard or prefix candidate. Raw identifiers can
-- also be followed immediately by a single pound token.
example : (grouped "/*λ*/ sink!{# # \"λ\" raw #x r#raw#x}").map TokenStream.trees = .ok
    [.leaf ⟨7, 11⟩ (.word "sink"), .leaf ⟨11, 12⟩ (.punct '!' .alone),
     .group .brace ⟨12, 13⟩ ⟨36, 37⟩
       [.leaf ⟨13, 14⟩ (.punct '#' .alone), .leaf ⟨15, 16⟩ (.punct '#' .alone),
        .leaf ⟨17, 21⟩ (.literal .string "\"λ\""), .leaf ⟨22, 25⟩ (.word "raw"),
        .leaf ⟨26, 27⟩ (.punct '#' .alone), .leaf ⟨27, 28⟩ (.word "x"),
        .leaf ⟨29, 34⟩ (.word "r#raw"), .leaf ⟨34, 35⟩ (.punct '#' .alone),
        .leaf ⟨35, 36⟩ (.word "x")]] := by cbv
example : issue (grouped "/*λ*/ sink!{#\"λ\"#}") =
    some (.lex, .unsupported, ⟨13, 15⟩, none) := by cbv
example : issue (grouped "/*λ*/ sink!{##}") =
    some (.lex, .unsupported, ⟨13, 15⟩, none) := by cbv
example : issue (grouped "/*λ*/ sink!{raw#x}") =
    some (.lex, .unsupported, ⟨13, 17⟩, none) := by cbv

end Silmaril.Languages.Rust.Frontend
