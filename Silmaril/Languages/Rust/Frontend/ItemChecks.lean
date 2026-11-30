module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Visibility.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # General item AST and diagnostic regressions from source -/

namespace Silmaril.Languages.Rust.Frontend

private def name (start stop : Nat) (text : String) (raw : Bool := false) : Ident :=
  ⟨⟨start, stop⟩, text, raw⟩

private def attrPath (span : Span) (spelling : String) : AttributePath :=
  ⟨span, none, ⟨span, spelling⟩, []⟩

private def docAttr (span : Span) (style : AttributeStyle) (spelling : String) : Attribute :=
  ⟨span, span, style, span, span, none, attrPath span "doc",
    .equals span [.leaf span (.literal .string spelling)]⟩

private def emptyFn (start : Nat) : FnItem :=
  ⟨⟨start, start + 9⟩, name (start + 3) (start + 4) "f", [], [], none,
    ⟨⟨start + 7, start + 9⟩, [], none⟩⟩

private def mixedSource :=
  "/*é*/ //! crate\n#![a]\n/// record\n#[b(x)]\npub(crate) struct r#gen {\n" ++
  "    /// field\n    pub(super) r#type: & /*ty*/ mut a::B<T>,\n    tag: ()\n}\n" ++
  "pub(self) struct Unit;\n#[c] pub use ::a::b::r#gen as r#type;\nuse self::d as _;\nfn f() {}\n"

private def firstFieldType : Ty :=
  .ref ⟨105, 125⟩ none .mutable
    (.multiPath ⟨118, 125⟩
      ⟨⟨name 118 119 "a", none⟩,
        ⟨⟨119, 121⟩, ⟨name 121 122 "B", some ⟨none, ⟨122, 123⟩,
          [.path ⟨123, 124⟩ (name 123 124 "T") []], [], ⟨124, 125⟩⟩⟩⟩, []⟩)

private def namedStruct : Decorated Item :=
  ⟨⟨[docAttr ⟨23, 33⟩ .outer "\" record\"",
      ⟨⟨34, 41⟩, ⟨34, 35⟩, .outer, ⟨35, 36⟩, ⟨40, 41⟩, none, attrPath ⟨36, 37⟩ "b",
        .delimited .paren ⟨37, 38⟩ ⟨39, 40⟩ [.leaf ⟨38, 39⟩ (.word "x")]⟩],
      some (.restricted ⟨42, 45⟩ ⟨45, 46⟩ .crate ⟨46, 51⟩ ⟨51, 52⟩)⟩,
    .structItem ⟨⟨53, 140⟩, ⟨53, 59⟩, name 60 65 "gen" true,
      .named ⟨66, 67⟩ ⟨139, 140⟩
        [⟨⟨[docAttr ⟨72, 81⟩ .outer "\" field\""],
           some (.restricted ⟨86, 89⟩ ⟨89, 90⟩ .super ⟨90, 95⟩ ⟨95, 96⟩)⟩,
          ⟨⟨97, 125⟩, name 97 103 "type" true, ⟨103, 104⟩, firstFieldType, some ⟨125, 126⟩⟩⟩,
         ⟨⟨[], none⟩, ⟨⟨131, 138⟩, name 131 134 "tag", ⟨134, 135⟩, .unit ⟨136, 138⟩, none⟩⟩]⟩⟩

private def aliasedImport : Decorated Item :=
  ⟨⟨[⟨⟨164, 168⟩, ⟨164, 165⟩, .outer, ⟨165, 166⟩, ⟨167, 168⟩, none,
        attrPath ⟨166, 167⟩ "c", .bare⟩], some (.pub ⟨169, 172⟩)⟩,
    .useItem ⟨⟨173, 201⟩, ⟨173, 176⟩,
      ⟨⟨177, 190⟩, some ⟨177, 179⟩, ⟨⟨179, 180⟩, "a"⟩,
        [⟨⟨180, 182⟩, ⟨⟨182, 183⟩, "b"⟩⟩, ⟨⟨183, 185⟩, ⟨⟨185, 190⟩, "r#gen"⟩⟩]⟩,
      some ⟨⟨191, 193⟩, .ident (name 194 200 "type" true)⟩, ⟨200, 201⟩⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile mixedSource = .ok
    ⟨⟨0, 230⟩, [docAttr ⟨7, 16⟩ (.inner ⟨7, 16⟩) "\" crate\"",
      ⟨⟨17, 22⟩, ⟨17, 18⟩, .inner ⟨18, 19⟩, ⟨19, 20⟩, ⟨21, 22⟩, none,
        attrPath ⟨20, 21⟩ "a", .bare⟩],
      [namedStruct,
       ⟨⟨[], some (.restricted ⟨141, 144⟩ ⟨144, 145⟩ .self ⟨145, 149⟩ ⟨149, 150⟩)⟩,
        .structItem ⟨⟨151, 163⟩, ⟨151, 157⟩, name 158 162 "Unit", .unit ⟨162, 163⟩⟩⟩,
       aliasedImport,
       ⟨⟨[], none⟩, .useItem ⟨⟨202, 219⟩, ⟨202, 205⟩,
          ⟨⟨206, 213⟩, none, ⟨⟨206, 210⟩, "self"⟩, [⟨⟨210, 212⟩, ⟨⟨212, 213⟩, "d"⟩⟩]⟩,
          some ⟨⟨214, 216⟩, .underscore ⟨217, 218⟩⟩, ⟨218, 219⟩⟩⟩,
       ⟨⟨[], none⟩, .fnItem (emptyFn 220)⟩]⟩ := by cbv

example : parseItemFile "struct Empty {} struct S { a: (), } use crate::X;" = .ok
    ⟨⟨0, 49⟩, [],
      [⟨⟨[], none⟩, .structItem ⟨⟨0, 15⟩, ⟨0, 6⟩, name 7 12 "Empty", .named ⟨13, 14⟩ ⟨14, 15⟩ []⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨16, 35⟩, ⟨16, 22⟩, name 23 24 "S",
        .named ⟨25, 26⟩ ⟨34, 35⟩ [⟨⟨[], none⟩,
          ⟨⟨27, 32⟩, name 27 28 "a", ⟨28, 29⟩, .unit ⟨30, 32⟩, some ⟨32, 33⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .useItem ⟨⟨36, 49⟩, ⟨36, 39⟩,
        ⟨⟨40, 48⟩, none, ⟨⟨40, 45⟩, "crate"⟩, [⟨⟨45, 47⟩, ⟨⟨47, 48⟩, "X"⟩⟩]⟩,
        none, ⟨48, 49⟩⟩⟩]⟩ := by cbv

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix "pub fn f() {} struct S;" = .ok
    (⟨⟨[], some (.pub ⟨0, 3⟩)⟩, .fnItem (emptyFn 4)⟩,
      [.leaf ⟨14, 20⟩ (.word "struct"), .leaf ⟨21, 22⟩ (.word "S"),
        .leaf ⟨22, 23⟩ (.punct ';' .alone)]) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (parseItemFile "struct S; #![a]") = some (.parse, .unsupported, ⟨10, 15⟩) := by cbv
example : issue (parseItemFile "#[a] #![b] struct S;") = some (.parse, .unsupported, ⟨5, 10⟩) := by cbv
example : issue (parseItemFile "struct S { #![a] f: T }") = some (.parse, .unsupported, ⟨11, 16⟩) := by cbv
example : issue (itemPrefix "#![a] use a;") = some (.parse, .unsupported, ⟨0, 5⟩) := by cbv
example : issue (parseItemFile "pub #[a] struct S;") = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue (parseItemFile "struct S {} #[a]") = some (.parse, .expected, ⟨16, 16⟩) := by cbv
example : issue (parseItemFile "pub() struct S;") = some (.parse, .expected, ⟨4, 4⟩) := by cbv
example : issue (parseItemFile "pub(crate self) struct S;") = some (.parse, .expected, ⟨4, 9⟩) := by cbv
example : issue (parseItemFile "pub(in crate) struct S;") = some (.parse, .expected, ⟨4, 6⟩) := by cbv
example : issue (parseItemFile "struct gen;") = some (.parse, .expected, ⟨7, 10⟩) := by cbv
example : issue (parseItemFile "struct S { a T }") = some (.parse, .expected, ⟨13, 14⟩) := by cbv
example : issue (parseItemFile "struct S { a: T b: T }") = some (.parse, .expected, ⟨16, 17⟩) := by cbv
example : issue (parseItemFile "struct S { a: }") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseItemFile "struct S { a: (]") = some (.group, .mismatchedClose, ⟨15, 16⟩) := by cbv
example : issue (parseItemFile "use a: :b;") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (parseItemFile "use a::;") = some (.parse, .expected, ⟨7, 8⟩) := by cbv
example : issue (parseItemFile "use a::b as;") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "use a::b") = some (.parse, .expected, ⟨8, 8⟩) := by cbv

-- The proof identifies the same exact suffix and annotation spans used by the
-- item parser. The suffix is arbitrary.
example (suffix : List TokenTree) :
    Grammar.parseVisibilityPrefix
      (.leaf ⟨0, 3⟩ (.word "pub") ::
        .group .paren ⟨3, 4⟩ ⟨9, 10⟩ [.leaf ⟨4, 9⟩ (.word "crate")] :: suffix) =
      .ok (some (.restricted ⟨0, 3⟩ ⟨3, 4⟩ .crate ⟨4, 9⟩ ⟨9, 10⟩), suffix) :=
  Grammar.parseVisibilityPrefix_complete .crate

end Silmaril.Languages.Rust.Frontend
