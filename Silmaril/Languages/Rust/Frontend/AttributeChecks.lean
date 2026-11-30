module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.AttributedFile
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # Exact Rust attribute parses and diagnostics from source text -/

namespace Silmaril.Languages.Rust.Frontend

private def simplePath (start stop : Nat) (spelling : String) : AttributePath :=
  let span : Span := ⟨start, stop⟩
  ⟨span, none, ⟨span, spelling⟩, []⟩

private def bareAttr (hash opener : Nat) (style : AttributeStyle) (name : String) : Attribute :=
  ⟨⟨hash, opener + 3⟩, ⟨hash, hash + 1⟩, style, ⟨opener, opener + 1⟩,
    ⟨opener + 2, opener + 3⟩, none, simplePath (opener + 1) (opener + 2) name, .bare⟩

private def emptyFn (start : Nat) (name : String) : FnItem :=
  ⟨⟨start, start + 9⟩, ⟨⟨start + 3, start + 4⟩, name, false⟩, [], [], none,
    ⟨⟨start + 7, start + 9⟩, [], none⟩⟩

-- The spans count UTF-8 bytes, including the trivia between the sigil tokens.
example : parseAttributedFile "/*é*/ # ![a]\n#![b]\n#[c]\n#[d]\nfn f() {}\nfn g() {}\n#[e]\nfn h() {}\n" =
    .ok ⟨⟨0, 65⟩, [bareAttr 7 10 (.inner ⟨9, 10⟩) "a", bareAttr 14 16 (.inner ⟨15, 16⟩) "b"],
      [⟨[bareAttr 20 21 .outer "c", bareAttr 25 26 .outer "d"], emptyFn 30 "f"⟩,
       ⟨[], emptyFn 40 "g"⟩, ⟨[bareAttr 50 51 .outer "e"], emptyFn 55 "h"⟩]⟩ := by cbv

example : parseAttributedFile "#![a]" =
    .ok ⟨⟨0, 5⟩, [bareAttr 0 2 (.inner ⟨1, 2⟩) "a"], []⟩ := by cbv

private def docAttr (span : Span) (style : AttributeStyle) (spelling : String) : Attribute :=
  ⟨span, span, style, span, span, none, simplePath span.startByte span.endByte "doc",
    .equals span [.leaf span (.literal .string spelling)]⟩

-- Every generated token uses the full comment span in UTF-8 bytes.
example : parseAttributedFile "//! é\r\n/*!i\nn*/\n/// λ\nfn f() {}\n/** 🦀 */\nfn g() {}" =
    .ok ⟨⟨0, 55⟩,
      [docAttr ⟨0, 6⟩ (.inner ⟨0, 6⟩) "\" é\"", docAttr ⟨8, 16⟩ (.inner ⟨8, 16⟩) "\"i\\nn\""],
      [⟨[docAttr ⟨17, 23⟩ .outer "\" λ\""], emptyFn 24 "f"⟩,
       ⟨[docAttr ⟨34, 45⟩ .outer "\" 🦀 \""], emptyFn 46 "g"⟩]⟩ := by cbv

example : parseAttributedFile "#[doc = \"é\\u{41}\"] fn f() {}" = .ok
    ⟨⟨0, 29⟩, [], [⟨[⟨⟨0, 19⟩, ⟨0, 1⟩, .outer, ⟨1, 2⟩, ⟨18, 19⟩, none,
      simplePath 2 5 "doc", .equals ⟨6, 7⟩
        [.leaf ⟨8, 18⟩ (.literal .string "\"é\\u{41}\"")]⟩], emptyFn 20 "f"⟩]⟩ := by cbv

private def attributePrefix (source : String) : Except Diagnostic (Option (Attribute × List TokenTree)) := do
  let stream ← (lex source).bind group
  Grammar.parseAttributePrefix stream.eofByte stream.trees

-- The prefix leaves arbitrary sibling tokens available to another item parser.
example : attributePrefix "#[unsafe(::crate::r#gen{a::b,[2]})] struct" = .ok (some
    (⟨⟨0, 35⟩, ⟨0, 1⟩, .outer, ⟨1, 2⟩, ⟨34, 35⟩, some ⟨⟨2, 8⟩, ⟨8, 9⟩, ⟨33, 34⟩⟩,
      ⟨⟨9, 23⟩, some ⟨9, 11⟩, ⟨⟨11, 16⟩, "crate"⟩, [(⟨16, 18⟩, ⟨⟨18, 23⟩, "r#gen"⟩)]⟩,
      .delimited .brace ⟨23, 24⟩ ⟨32, 33⟩
        [.leaf ⟨24, 25⟩ (.word "a"), .leaf ⟨25, 26⟩ (.punct ':' .joint),
         .leaf ⟨26, 27⟩ (.punct ':' .alone), .leaf ⟨27, 28⟩ (.word "b"),
         .leaf ⟨28, 29⟩ (.punct ',' .alone),
         .group .bracket ⟨29, 30⟩ ⟨31, 32⟩ [.leaf ⟨30, 31⟩ (.decimal "2")]]⟩,
      [.leaf ⟨36, 42⟩ (.word "struct")])) := by cbv

example : attributePrefix "fn f() {}" = .ok none := by cbv

example : parseAttributedFile "#[doc = concat!(1, 2)] fn f() {}" = .ok
    ⟨⟨0, 32⟩, [], [⟨[⟨⟨0, 22⟩, ⟨0, 1⟩, .outer, ⟨1, 2⟩, ⟨21, 22⟩, none,
      simplePath 2 5 "doc", .equals ⟨6, 7⟩
        [.leaf ⟨8, 14⟩ (.word "concat"), .leaf ⟨14, 15⟩ (.punct '!' .alone),
         .group .paren ⟨15, 16⟩ ⟨20, 21⟩
           [.leaf ⟨16, 17⟩ (.decimal "1"), .leaf ⟨17, 18⟩ (.punct ',' .alone),
            .leaf ⟨19, 20⟩ (.decimal "2")]]⟩], emptyFn 23 "f"⟩]⟩ := by cbv

example : (attributePrefix "#[a[]]").map (Option.map fun (attr, _) => attr.input) =
    .ok (some (.delimited .bracket ⟨3, 4⟩ ⟨4, 5⟩ [])) := by cbv
example : (attributePrefix "#[a()]").map (Option.map fun (attr, _) => attr.input) =
    .ok (some (.delimited .paren ⟨3, 4⟩ ⟨4, 5⟩ [])) := by cbv

private def plainSource := "fn f<T>(x: T) -> T { x } fn g() {}"

example : (parseAttributedFile plainSource).map
    (fun file => (⟨file.span, file.items.map AttributedFnItem.item⟩ : File)) =
    parseFile plainSource := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (parseFile "#[a] fn f() {}") = some (.parse, .expected, ⟨0, 1⟩) := by cbv
example : issue (parseFile "/// λ\nfn f() {}") = some (.parse, .expected, ⟨0, 6⟩) := by cbv
example : issue (parseAttributedFile "fn f() {} #![a]") =
    some (.parse, .unsupported, ⟨10, 15⟩) := by cbv
example : issue (parseAttributedFile "fn f() {}\n//! λ") =
    some (.parse, .unsupported, ⟨10, 16⟩) := by cbv
example : issue (parseAttributedFile "#[a] #![b] fn f() {}") =
    some (.parse, .unsupported, ⟨5, 10⟩) := by cbv
example : issue (parseAttributedFile "#[a] /*é*/") = some (.parse, .expected, ⟨11, 11⟩) := by cbv
example : issue (parseAttributedFile "#[a] struct S {}") = some (.parse, .expected, ⟨5, 11⟩) := by cbv
example : issue (parseAttributedFile "fn f() { #![a] }") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (parseAttributedFile "fn f() { #[a] x; }") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (parseAttributedFile "fn f(#[a] x: T) {}") = some (.parse, .expected, ⟨5, 6⟩) := by cbv

example : issue (attributePrefix "#(a)") = some (.parse, .expected, ⟨1, 4⟩) := by cbv
example : issue (attributePrefix " #!![a]") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (attributePrefix "#[]") = some (.parse, .expected, ⟨2, 2⟩) := by cbv
example : issue (attributePrefix "#[a::]") = some (.parse, .expected, ⟨5, 5⟩) := by cbv
example : issue (attributePrefix "#[a: :b]") = some (.parse, .trailingInput, ⟨3, 4⟩) := by cbv
example : issue (attributePrefix "#[gen]") = some (.parse, .expected, ⟨2, 5⟩) := by cbv
example : issue (attributePrefix "#[a < T >]") = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv
example : issue (attributePrefix "#[a = ]") = some (.parse, .expected, ⟨6, 6⟩) := by cbv
example : issue (attributePrefix "#[a=>b]") = some (.parse, .expected, ⟨3, 5⟩) := by cbv
example : issue (attributePrefix "#[a() b]") = some (.parse, .trailingInput, ⟨6, 7⟩) := by cbv
example : issue (attributePrefix "#[unsafe(a) b]") = some (.parse, .trailingInput, ⟨12, 13⟩) := by cbv
example : issue (attributePrefix "#[unsafe[a]]") = some (.parse, .expected, ⟨8, 11⟩) := by cbv
example : issue (attributePrefix "#[a = (1]]") = some (.group, .mismatchedClose, ⟨8, 9⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
