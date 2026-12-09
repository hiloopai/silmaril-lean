module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import Silmaril.Languages.Rust.Grammar.ModuleBody.Thms
import Silmaril.Languages.Rust.Grammar.TupleStruct.Thms
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import Silmaril.Languages.Rust.Grammar.Visibility.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
meta import Silmaril.Languages.Rust.Frontend.Items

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

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    attrPath ⟨bracket + 1, bracket + 2⟩ spelling, .bare⟩

private def tupleStruct : StructItem :=
  ⟨⟨12, 54⟩, ⟨12, 18⟩, name 19 20 "T", .tuple ⟨20, 21⟩ ⟨52, 53⟩
    [⟨⟨[bareAttr 21 "a"], some (.restricted ⟨26, 29⟩ ⟨29, 30⟩ .crate ⟨30, 35⟩ ⟨35, 36⟩)⟩,
        ⟨⟨37, 39⟩, .path ⟨37, 39⟩ (name 37 39 "u8") [], some ⟨39, 40⟩⟩⟩,
      ⟨⟨[], some (.pub ⟨41, 44⟩)⟩,
        ⟨⟨45, 51⟩, .tuple ⟨45, 51⟩ ⟨45, 46⟩ [.path ⟨46, 49⟩ (name 46 49 "u16") []]
          [⟨49, 50⟩] ⟨50, 51⟩, some ⟨51, 52⟩⟩⟩] ⟨53, 54⟩⟩

example : parseItemFile "mod m { pub struct T(#[a] pub(crate) u8, pub (u16,),); struct N {} struct U; }" =
    .ok ⟨⟨0, 78⟩, [], [⟨⟨[], none⟩, .modItem ⟨⟨0, 78⟩, ⟨0, 3⟩, name 4 5 "m",
      .inline ⟨6, 7⟩ ⟨77, 78⟩ []
        [⟨⟨[], some (.pub ⟨8, 11⟩)⟩, .structItem tupleStruct⟩,
          ⟨⟨[], none⟩, .structItem ⟨⟨55, 66⟩, ⟨55, 61⟩, name 62 63 "N", .named ⟨64, 65⟩ ⟨65, 66⟩ []⟩⟩,
          ⟨⟨[], none⟩, .structItem ⟨⟨67, 76⟩, ⟨67, 73⟩, name 74 75 "U", .unit ⟨75, 76⟩⟩⟩]⟩⟩]⟩ := by cbv

private def simpleTupleTail : List TokenTree :=
  [.leaf ⟨15, 18⟩ (.word "fn")]

private def simpleTupleTrees : List TokenTree :=
  [.leaf ⟨0, 6⟩ (.word "struct"), .leaf ⟨7, 8⟩ (.word "S"),
    .group .paren ⟨8, 9⟩ ⟨11, 12⟩ [.leaf ⟨9, 11⟩ (.word "u8")],
    .leaf ⟨12, 13⟩ (.punct ';' .alone)] ++ simpleTupleTail

private def simpleTuple : StructItem :=
  ⟨⟨0, 13⟩, ⟨0, 6⟩, name 7 8 "S", .tuple ⟨8, 9⟩ ⟨11, 12⟩
    [⟨⟨[], none⟩, ⟨⟨9, 11⟩, .path ⟨9, 11⟩ (name 9 11 "u8") [], none⟩⟩] ⟨12, 13⟩⟩

private theorem simpleTupleDerivation : Grammar.TupleStructPrefix
    (fun eof ts v suffix => Grammar.parseIdentPrefix eof ts = .ok (v, suffix))
    (fun eof ts v suffix => Grammar.parseTupleFieldDecorationPrefix eof ts = .ok (v, suffix))
    (fun eof ts v suffix => Grammar.parseTyPrefix eof ts = .ok (v, suffix))
    18 simpleTupleTrees simpleTuple simpleTupleTail := by
  apply Grammar.TupleStructPrefix.tuple
    (input := simpleTupleTrees.drop 1) (keyword := ⟨0, 6⟩) (semi := ⟨12, 13⟩)
    (children := [.leaf ⟨9, 11⟩ (.word "u8")])
  · cbv
  · apply Grammar.TupleFields.cons (fuel := 0) (tail := .empty)
    apply Grammar.TupleFieldPrefix.field (ending := .eof) (value := .path ⟨9, 11⟩ (name 9 11 "u8") [])
    all_goals cbv

example : Grammar.parseTupleStructPrefix 18 simpleTupleTrees = .ok (simpleTuple, simpleTupleTail) :=
  Grammar.parseTupleStructPrefix_iff.mpr simpleTupleDerivation

example : Grammar.parseItemPrefix 18 simpleTupleTrees =
    .ok (⟨⟨[], none⟩, .structItem simpleTuple⟩, simpleTupleTail) :=
  Grammar.parseItemPrefix_of_tupleStruct (by cbv) simpleTupleDerivation

example : (Item.structItem simpleTuple).span = ⟨0, 13⟩ := rfl

example : parseItemFile "struct Z();" =
    .ok ⟨⟨0, 11⟩, [], [⟨⟨[], none⟩,
      .structItem ⟨⟨0, 11⟩, ⟨0, 6⟩, name 7 8 "Z", .tuple ⟨8, 9⟩ ⟨9, 10⟩ [] ⟨10, 11⟩⟩⟩]⟩ := by cbv

example : (parseFile "struct Z();").isOk = false := by cbv
example : (parseItemFile "fn f() { struct Z(); }").isOk = false := by cbv

-- The closing parenthesis, following item, and enclosing module EOF give
-- different failure locations. None may be silently eaten as a terminator.
example : (["struct T(u8 u8);", "struct T(pub);", "struct T(u8)  ",
    "struct T(u8) struct U;", "mod m { struct T() }"].map fun source =>
      (parseItemFile source).mapError (fun d => (d.phase, d.code, d.span))) =
    [.error (.parse, .expected, ⟨12, 14⟩), .error (.parse, .expected, ⟨12, 12⟩),
     .error (.parse, .expected, ⟨14, 14⟩), .error (.parse, .expected, ⟨13, 19⟩),
     .error (.parse, .expected, ⟨19, 19⟩)] := by cbv

example : (parseItemFile "r#struct!();").isOk = true := by cbv
example : (Grammar.parseTupleStructPrefix 13
    [.leaf ⟨0, 8⟩ (.word "r#struct"), .leaf ⟨9, 10⟩ (.word "T"),
      .group .paren ⟨10, 11⟩ ⟨11, 12⟩ [], .leaf ⟨12, 13⟩ (.punct ';' .alone)]).isOk = false := by cbv

#print axioms Grammar.parseTupleStructPrefix_iff
#print axioms Grammar.parseItemPrefix_of_tupleStruct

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

private def nestedSource :=
  "/*é*/ #![f]\n#[m] pub(crate) mod r#gen {\n  //! café\n  #![i]\n" ++
  "  #[a] #[b] enum E {\n    #[x] #[y] pub U,\n    T(#[z] pub (), pub(self) u8,),\n" ++
  "    N { #[w] pub(super) r#type: (), },\n    Z(),\n    Q{}\n  }\n" ++
  "  mod inner { #[s] struct S; use a; fn f() {} }\n" ++
  "  #[path = \"ignored.rs\"] mod ext;\n}\nmod empty {}\nenum Empty {}\n"

private def nestedEnum : Decorated Item :=
  ⟨⟨[bareAttr 63 "a", bareAttr 68 "b"], none⟩,
    .enumItem ⟨⟨73, 197⟩, ⟨73, 77⟩, name 78 79 "E", ⟨80, 81⟩, ⟨196, 197⟩,
      [⟨⟨[bareAttr 86 "x", bareAttr 91 "y"], some (.pub ⟨96, 99⟩)⟩,
        ⟨⟨100, 101⟩, name 100 101 "U", .unit, some ⟨101, 102⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨107, 136⟩, name 107 108 "T",
         .tuple ⟨108, 109⟩ ⟨135, 136⟩
           [⟨⟨[bareAttr 109 "z"], some (.pub ⟨114, 117⟩)⟩,
             ⟨⟨118, 120⟩, .unit ⟨118, 120⟩, some ⟨120, 121⟩⟩⟩,
            ⟨⟨[], some (.restricted ⟨122, 125⟩ ⟨125, 126⟩ .self ⟨126, 130⟩ ⟨130, 131⟩)⟩,
             ⟨⟨132, 134⟩, .path ⟨132, 134⟩ (name 132 134 "u8") [], some ⟨134, 135⟩⟩⟩],
         some ⟨136, 137⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨142, 175⟩, name 142 143 "N",
         .named ⟨144, 145⟩ ⟨174, 175⟩
           [⟨⟨[bareAttr 146 "w"], some (.restricted ⟨151, 154⟩ ⟨154, 155⟩ .super ⟨155, 160⟩ ⟨160, 161⟩)⟩,
             ⟨⟨162, 172⟩, name 162 168 "type" true, ⟨168, 169⟩, .unit ⟨170, 172⟩, some ⟨172, 173⟩⟩⟩],
         some ⟨175, 176⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨181, 184⟩, name 181 182 "Z", .tuple ⟨182, 183⟩ ⟨183, 184⟩ [], some ⟨184, 185⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨190, 193⟩, name 190 191 "Q", .named ⟨191, 192⟩ ⟨192, 193⟩ [], none⟩⟩]⟩⟩

private def innerModule : Decorated Item :=
  ⟨⟨[], none⟩, .modItem ⟨⟨200, 245⟩, ⟨200, 203⟩, name 204 209 "inner",
    .inline ⟨210, 211⟩ ⟨244, 245⟩ []
      [⟨⟨[bareAttr 212 "s"], none⟩,
        .structItem ⟨⟨217, 226⟩, ⟨217, 223⟩, name 224 225 "S", .unit ⟨225, 226⟩⟩⟩,
       ⟨⟨[], none⟩, .useItem ⟨⟨227, 233⟩, ⟨227, 230⟩,
         ⟨⟨231, 232⟩, none, ⟨⟨231, 232⟩, "a"⟩, []⟩, none, ⟨232, 233⟩⟩⟩,
       ⟨⟨[], none⟩, .fnItem (emptyFn 234)⟩]⟩⟩

private def externalModule : Decorated Item :=
  ⟨⟨[⟨⟨248, 270⟩, ⟨248, 249⟩, .outer, ⟨249, 250⟩, ⟨269, 270⟩, none, attrPath ⟨250, 254⟩ "path",
      .equals ⟨255, 256⟩ [.leaf ⟨257, 269⟩ (.literal .string "\"ignored.rs\"")]⟩], none⟩,
    .modItem ⟨⟨271, 279⟩, ⟨271, 274⟩, name 275 278 "ext", .declaration ⟨278, 279⟩⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile nestedSource = .ok
    ⟨⟨0, 309⟩, [bareAttr 7 "f" true],
      [⟨⟨[bareAttr 13 "m"], some (.restricted ⟨18, 21⟩ ⟨21, 22⟩ .crate ⟨22, 27⟩ ⟨27, 28⟩)⟩,
        .modItem ⟨⟨29, 281⟩, ⟨29, 32⟩, name 33 38 "gen" true,
          .inline ⟨39, 40⟩ ⟨280, 281⟩
            [docAttr ⟨43, 52⟩ (.inner ⟨43, 52⟩) "\" café\"", bareAttr 55 "i" true]
            [nestedEnum, innerModule, externalModule]⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨282, 294⟩, ⟨282, 285⟩, name 286 291 "empty",
         .inline ⟨292, 293⟩ ⟨293, 294⟩ [] []⟩⟩,
       ⟨⟨[], none⟩, .enumItem ⟨⟨295, 308⟩, ⟨295, 299⟩, name 300 305 "Empty",
         ⟨306, 307⟩, ⟨307, 308⟩, []⟩⟩]⟩ := by cbv

example : parseItemFile "enum E { A(T), } mod m { #![a] }" = .ok
    ⟨⟨0, 32⟩, [],
      [⟨⟨[], none⟩, .enumItem ⟨⟨0, 16⟩, ⟨0, 4⟩, name 5 6 "E", ⟨7, 8⟩, ⟨15, 16⟩,
         [⟨⟨[], none⟩, ⟨⟨9, 13⟩, name 9 10 "A", .tuple ⟨10, 11⟩ ⟨12, 13⟩
           [⟨⟨[], none⟩, ⟨⟨11, 12⟩, .path ⟨11, 12⟩ (name 11 12 "T") [], none⟩⟩], some ⟨13, 14⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨17, 32⟩, ⟨17, 20⟩, name 21 22 "m",
         .inline ⟨23, 24⟩ ⟨31, 32⟩ [bareAttr 25 "a" true] []⟩⟩]⟩ := by cbv

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix "pub fn f() {} struct S;" = .ok
    (⟨⟨[], some (.pub ⟨0, 3⟩)⟩, .fnItem (emptyFn 4)⟩,
      [.leaf ⟨14, 20⟩ (.word "struct"), .leaf ⟨21, 22⟩ (.word "S"),
        .leaf ⟨22, 23⟩ (.punct ';' .alone)]) := by cbv

example : itemPrefix "mod a { mod b; } enum E {}" = .ok
    (⟨⟨[], none⟩, .modItem ⟨⟨0, 16⟩, ⟨0, 3⟩, name 4 5 "a",
      .inline ⟨6, 7⟩ ⟨15, 16⟩ []
        [⟨⟨[], none⟩, .modItem ⟨⟨8, 14⟩, ⟨8, 11⟩, name 12 13 "b", .declaration ⟨13, 14⟩⟩⟩]⟩⟩,
      [.leaf ⟨17, 21⟩ (.word "enum"), .leaf ⟨22, 23⟩ (.word "E"),
        .group .brace ⟨24, 25⟩ ⟨25, 26⟩ []]) := by cbv

private def macroSource :=
  "/// café\n#[a]\n::dep::r#gen ! [r#\"é;\"#, (0b10, {0o7; 0x_FF})] ;\n" ++
  "mod outer { mod inner { self::r#mod!{;} struct S; } super::r#fn!(;); }\nuse crate::x;"

private def bracketMacro : Decorated Item :=
  ⟨⟨[docAttr ⟨0, 9⟩ .outer "\" café\"", bareAttr 10 "a"], none⟩,
    .macroItem ⟨⟨⟨15, 62⟩,
      ⟨⟨15, 27⟩, some ⟨15, 17⟩, ⟨⟨17, 20⟩, "dep"⟩, [⟨⟨20, 22⟩, ⟨⟨22, 27⟩, "r#gen"⟩⟩]⟩,
      ⟨28, 29⟩, ⟨.bracket, ⟨30, 31⟩, ⟨61, 62⟩,
        [.leaf ⟨31, 39⟩ (.literal .rawString "r#\"é;\"#"), .leaf ⟨39, 40⟩ (.punct ',' .alone),
         .group .paren ⟨41, 42⟩ ⟨60, 61⟩
           [.leaf ⟨42, 46⟩ (.literal .binary "0b10"), .leaf ⟨46, 47⟩ (.punct ',' .alone),
            .group .brace ⟨48, 49⟩ ⟨59, 60⟩
              [.leaf ⟨49, 52⟩ (.literal .octal "0o7"), .leaf ⟨52, 53⟩ (.punct ';' .alone),
               .leaf ⟨54, 59⟩ (.literal .hexadecimal "0x_FF")]]]⟩⟩, some ⟨63, 64⟩⟩⟩

private def braceMacro : Decorated Item :=
  ⟨⟨[], none⟩, .macroItem ⟨⟨⟨89, 104⟩,
    ⟨⟨89, 100⟩, none, ⟨⟨89, 93⟩, "self"⟩, [⟨⟨93, 95⟩, ⟨⟨95, 100⟩, "r#mod"⟩⟩]⟩,
    ⟨100, 101⟩, ⟨.brace, ⟨101, 102⟩, ⟨103, 104⟩, [.leaf ⟨102, 103⟩ (.punct ';' .alone)]⟩⟩, none⟩⟩

private def parenMacro : Decorated Item :=
  ⟨⟨[], none⟩, .macroItem ⟨⟨⟨117, 132⟩,
    ⟨⟨117, 128⟩, none, ⟨⟨117, 122⟩, "super"⟩, [⟨⟨122, 124⟩, ⟨⟨124, 128⟩, "r#fn"⟩⟩]⟩,
    ⟨128, 129⟩, ⟨.paren, ⟨129, 130⟩, ⟨131, 132⟩, [.leaf ⟨130, 131⟩ (.punct ';' .alone)]⟩⟩,
    some ⟨132, 133⟩⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile macroSource = .ok
    ⟨⟨0, 149⟩, [],
      [bracketMacro,
       ⟨⟨[], none⟩, .modItem ⟨⟨65, 135⟩, ⟨65, 68⟩, name 69 74 "outer",
         .inline ⟨75, 76⟩ ⟨134, 135⟩ []
          [⟨⟨[], none⟩, .modItem ⟨⟨77, 116⟩, ⟨77, 80⟩, name 81 86 "inner",
            .inline ⟨87, 88⟩ ⟨115, 116⟩ []
              [braceMacro,
               ⟨⟨[], none⟩, .structItem ⟨⟨105, 114⟩, ⟨105, 111⟩, name 112 113 "S", .unit ⟨113, 114⟩⟩⟩]⟩⟩,
           parenMacro]⟩⟩,
       ⟨⟨[], none⟩, .useItem ⟨⟨136, 149⟩, ⟨136, 139⟩,
         ⟨⟨140, 148⟩, none, ⟨⟨140, 145⟩, "crate"⟩, [⟨⟨145, 147⟩, ⟨⟨147, 148⟩, "x"⟩⟩]⟩,
         none, ⟨148, 149⟩⟩⟩]⟩ := by cbv

example : [bracketMacro, braceMacro, parenMacro].map (fun item => item.value.span) =
    [⟨15, 64⟩, ⟨89, 104⟩, ⟨117, 133⟩] := rfl

#guard match parseItemFile "::δx::r#gen![r#\"é;\"# 0b10 0o7 0x_FF];" with
  | .ok ⟨⟨0, 39⟩, [], [⟨⟨[], none⟩, .macroItem ⟨⟨⟨0, 38⟩,
      ⟨⟨0, 12⟩, some ⟨0, 2⟩, ⟨⟨2, 5⟩, "δx"⟩, [⟨⟨5, 7⟩, ⟨⟨7, 12⟩, "r#gen"⟩⟩]⟩,
      ⟨12, 13⟩, ⟨.bracket, ⟨13, 14⟩, ⟨37, 38⟩,
        [.leaf ⟨14, 22⟩ (.literal .rawString "r#\"é;\"#"), .leaf ⟨23, 27⟩ (.literal .binary "0b10"),
         .leaf ⟨28, 31⟩ (.literal .octal "0o7"), .leaf ⟨32, 37⟩ (.literal .hexadecimal "0x_FF")]⟩⟩,
      some ⟨38, 39⟩⟩⟩]⟩ => true
  | _ => false

example : itemPrefix "m![] ; mod n;" = .ok
    (⟨⟨[], none⟩, .macroItem ⟨⟨⟨0, 4⟩, ⟨⟨0, 1⟩, none, ⟨⟨0, 1⟩, "m"⟩, []⟩,
      ⟨1, 2⟩, ⟨.bracket, ⟨2, 3⟩, ⟨3, 4⟩, []⟩⟩, some ⟨5, 6⟩⟩⟩,
      [.leaf ⟨7, 10⟩ (.word "mod"), .leaf ⟨11, 12⟩ (.word "n"),
        .leaf ⟨12, 13⟩ (.punct ';' .alone)]) := by cbv

example : itemPrefix "m!{;} ; next![];" = .ok
    (⟨⟨[], none⟩, .macroItem ⟨⟨⟨0, 5⟩, ⟨⟨0, 1⟩, none, ⟨⟨0, 1⟩, "m"⟩, []⟩,
      ⟨1, 2⟩, ⟨.brace, ⟨2, 3⟩, ⟨4, 5⟩, [.leaf ⟨3, 4⟩ (.punct ';' .alone)]⟩⟩, none⟩⟩,
      [.leaf ⟨6, 7⟩ (.punct ';' .alone), .leaf ⟨8, 12⟩ (.word "next"), .leaf ⟨12, 13⟩ (.punct '!' .alone),
        .group .bracket ⟨13, 14⟩ ⟨14, 15⟩ [], .leaf ⟨15, 16⟩ (.punct ';' .alone)]) := by cbv

example : itemPrefix "r#mod!{} mod m;" = .ok
    (⟨⟨[], none⟩, .macroItem ⟨⟨⟨0, 8⟩, ⟨⟨0, 5⟩, none, ⟨⟨0, 5⟩, "r#mod"⟩, []⟩,
      ⟨5, 6⟩, ⟨.brace, ⟨6, 7⟩, ⟨7, 8⟩, []⟩⟩, none⟩⟩,
      [.leaf ⟨9, 12⟩ (.word "mod"), .leaf ⟨13, 14⟩ (.word "m"),
        .leaf ⟨14, 15⟩ (.punct ';' .alone)]) := by cbv

-- The final word in this payload falls outside the macro rule grammar.
private def bracketDefinition : MacroRulesItem :=
  ⟨⟨7, 56⟩, ⟨7, 18⟩, ⟨19, 20⟩, name 21 29 "東京" true,
    ⟨.bracket, ⟨30, 31⟩, ⟨53, 54⟩,
      [.group .paren ⟨31, 32⟩ ⟨39, 40⟩
         [.leaf ⟨32, 33⟩ (.punct '$' .alone), .leaf ⟨33, 34⟩ (.word "x"),
          .leaf ⟨34, 35⟩ (.punct ':' .alone), .leaf ⟨35, 39⟩ (.word "expr")],
       .leaf ⟨41, 42⟩ (.punct '=' .joint), .leaf ⟨42, 43⟩ (.punct '>' .alone),
       .group .brace ⟨44, 45⟩ ⟨47, 48⟩
         [.leaf ⟨45, 46⟩ (.punct '$' .alone), .leaf ⟨46, 47⟩ (.word "x")],
       .leaf ⟨48, 49⟩ (.punct ';' .alone), .leaf ⟨50, 53⟩ (.word "odd")]⟩,
    some ⟨55, 56⟩⟩

set_option maxRecDepth 4096 in
example : itemPrefix "/*λ*/ macro_rules ! r#東京 [($x:expr) => {$x}; odd] ; struct Next;" = .ok
    (⟨⟨[], none⟩, .macroRulesItem bracketDefinition⟩,
      [.leaf ⟨57, 63⟩ (.word "struct"), .leaf ⟨64, 68⟩ (.word "Next"),
       .leaf ⟨68, 69⟩ (.punct ';' .alone)]) := by cbv

example : (Item.macroRulesItem bracketDefinition).span = ⟨7, 56⟩ := rfl

#guard match parseItemFile "#![x] #[y] macro_rules! m {} macro_rules!{}" with
  | .ok ⟨_, [_], [⟨⟨[_], none⟩, .macroRulesItem _⟩, ⟨⟨[], none⟩, .macroItem _⟩]⟩ => true
  | _ => false

example : itemPrefix "macro_rules! m {}; tail![];" = .ok
    (⟨⟨[], none⟩, .macroRulesItem
      ⟨⟨0, 17⟩, ⟨0, 11⟩, ⟨11, 12⟩, name 13 14 "m", ⟨.brace, ⟨15, 16⟩, ⟨16, 17⟩, []⟩, none⟩⟩,
      [.leaf ⟨17, 18⟩ (.punct ';' .alone), .leaf ⟨19, 23⟩ (.word "tail"),
       .leaf ⟨23, 24⟩ (.punct '!' .alone), .group .bracket ⟨24, 25⟩ ⟨25, 26⟩ [],
       .leaf ⟨26, 27⟩ (.punct ';' .alone)]) := by cbv

example : parseItemFile ("mod a { #![x] mod b { /// doc\n#[y] " ++
      "macro_rules! union(() => {}); macro_rules!{} } struct S; }") = .ok
    ⟨⟨0, 93⟩, [], [⟨⟨[], none⟩, .modItem ⟨⟨0, 93⟩, ⟨0, 3⟩, name 4 5 "a",
      .inline ⟨6, 7⟩ ⟨92, 93⟩ [bareAttr 8 "x" true]
        [⟨⟨[], none⟩, .modItem ⟨⟨14, 81⟩, ⟨14, 17⟩, name 18 19 "b",
          .inline ⟨20, 21⟩ ⟨80, 81⟩ []
            [⟨⟨[docAttr ⟨22, 29⟩ .outer "\" doc\"", bareAttr 30 "y"], none⟩, .macroRulesItem
              ⟨⟨35, 64⟩, ⟨35, 46⟩, ⟨46, 47⟩, name 48 53 "union",
                ⟨.paren, ⟨53, 54⟩, ⟨62, 63⟩, [.group .paren ⟨54, 55⟩ ⟨55, 56⟩ [],
                  .leaf ⟨57, 58⟩ (.punct '=' .joint), .leaf ⟨58, 59⟩ (.punct '>' .alone),
                  .group .brace ⟨60, 61⟩ ⟨61, 62⟩ []]⟩, some ⟨63, 64⟩⟩⟩,
             ⟨⟨[], none⟩, .macroItem ⟨⟨⟨65, 79⟩, ⟨⟨65, 76⟩, none, ⟨⟨65, 76⟩, "macro_rules"⟩, []⟩,
               ⟨76, 77⟩, ⟨.brace, ⟨77, 78⟩, ⟨78, 79⟩, []⟩⟩, none⟩⟩]⟩⟩,
         ⟨⟨[], none⟩, .structItem ⟨⟨82, 91⟩, ⟨82, 88⟩, name 89 90 "S", .unit ⟨90, 91⟩⟩⟩]⟩⟩]⟩ := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (parseItemFile "macro_rules! m {};") = some (.parse, .expected, ⟨17, 18⟩) := by cbv
example : issue (itemPrefix "macro_rules! m () /*λ*/") = some (.parse, .expected, ⟨24, 24⟩) := by cbv
example : issue (itemPrefix "macro_rules! m [] struct S;") = some (.parse, .expected, ⟨18, 24⟩) := by cbv
example : issue (itemPrefix "macro_rules! m {") = some (.group, .unclosedGroup, ⟨16, 16⟩) := by cbv
example : issue (itemPrefix "macro_rules! m [}") = some (.group, .mismatchedClose, ⟨16, 17⟩) := by cbv
example : issue (itemPrefix "macro_rules! r#self {}") = some (.lex, .invalidLexeme, ⟨13, 19⟩) := by cbv
example : issue (parseItemFile "pub macro_rules! m {}") = some (.parse, .unsupported, ⟨0, 3⟩) := by cbv
example : issue (parseItemFile "pub(crate) macro_rules! m {}") = some (.parse, .unsupported, ⟨0, 10⟩) := by cbv
example : issue (parseItemFile "pub(in crate) macro_rules! m {}") = some (.parse, .unsupported, ⟨0, 13⟩) := by cbv
example : issue (parseItemFile "mod a { macro_rules! m () } ;") = some (.parse, .expected, ⟨26, 26⟩) := by cbv
example : issue (parseItemFile "mod a { macro_rules! m } struct Tail;") = some (.parse, .expected, ⟨23, 23⟩) := by cbv
example : issue (parseItemFile "mod a { macro_rules! m {}; }") = some (.parse, .expected, ⟨25, 26⟩) := by cbv
example : issue (parseItemFile "mod a { macro_rules! m {} #![a] }") =
    some (.parse, .unsupported, ⟨26, 31⟩) := by cbv

example : issue (parseItemFile "struct S; #![a]") = some (.parse, .unsupported, ⟨10, 15⟩) := by cbv
example : issue (parseItemFile "#[a] #![b] struct S;") = some (.parse, .unsupported, ⟨5, 10⟩) := by cbv
example : issue (parseItemFile "struct S { #![a] f: T }") = some (.parse, .unsupported, ⟨11, 16⟩) := by cbv
example : issue (itemPrefix "#![a] use a;") = some (.parse, .unsupported, ⟨0, 5⟩) := by cbv
example : issue (parseItemFile "pub #[a] struct S;") = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue (parseItemFile "struct S {} #[a]") = some (.parse, .expected, ⟨16, 16⟩) := by cbv
example : issue (parseItemFile "pub() struct S;") = some (.parse, .expected, ⟨4, 4⟩) := by cbv
example : issue (parseItemFile "pub(crate self) struct S;") = some (.parse, .expected, ⟨4, 9⟩) := by cbv
example : issue (parseItemFile "struct gen;") = some (.parse, .expected, ⟨7, 10⟩) := by cbv
example : issue (parseItemFile "struct S { a T }") = some (.parse, .expected, ⟨13, 14⟩) := by cbv
example : issue (parseItemFile "struct S { a: T b: T }") = some (.parse, .expected, ⟨16, 17⟩) := by cbv
example : issue (parseItemFile "struct S { a: }") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseItemFile "struct S { a: (]") = some (.group, .mismatchedClose, ⟨15, 16⟩) := by cbv
example : issue (parseItemFile "use a: :b;") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (parseItemFile "use a::;") = some (.parse, .expected, ⟨7, 8⟩) := by cbv
example : issue (parseItemFile "use a::b as;") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "use a::b") = some (.parse, .expected, ⟨8, 8⟩) := by cbv

example : issue (parseItemFile "enum E { A B }") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "enum E { A,, }") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "enum E { , }") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (parseItemFile "enum E { A = 1 }") = some (.parse, .unsupported, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "enum E { A() = 1 }") = some (.parse, .unsupported, ⟨13, 14⟩) := by cbv
example : issue (parseItemFile "enum E { A { x T } }") = some (.parse, .expected, ⟨15, 16⟩) := by cbv
example : issue (parseItemFile "enum E { A(#![a] T) }") = some (.parse, .unsupported, ⟨11, 16⟩) := by cbv
example : issue (parseItemFile "enum E { #![a] A }") = some (.parse, .unsupported, ⟨9, 14⟩) := by cbv
example : issue (parseItemFile "enum E { #[a] }") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseItemFile "#[cfg(any())] enum E { A = 1 }") =
    some (.parse, .unsupported, ⟨25, 26⟩) := by cbv
example : issue (parseItemFile "mod m { struct S; #![a] }") = some (.parse, .unsupported, ⟨18, 23⟩) := by cbv
example : issue (parseItemFile "mod m { #[a] #![b] struct S; }") =
    some (.parse, .unsupported, ⟨13, 18⟩) := by cbv
example : issue (parseItemFile "mod m { #[a] }") = some (.parse, .expected, ⟨13, 13⟩) := by cbv
example : issue (parseItemFile "mod m { mod child }") = some (.parse, .expected, ⟨18, 18⟩) := by cbv
example : issue (parseItemFile "mod m //é") = some (.parse, .expected, ⟨10, 10⟩) := by cbv
example : issue (parseItemFile "mod m ( )") = some (.parse, .expected, ⟨6, 9⟩) := by cbv
example : issue (parseItemFile "mod m { enum E { A(] } }") = some (.group, .mismatchedClose, ⟨19, 20⟩) := by cbv
example : issue (parseItemFile "mod m { const C: u8 = 0; }") = some (.parse, .expected, ⟨8, 13⟩) := by cbv
example : issue (parseItemFile "unsafe mod m {}") = some (.parse, .unsupported, ⟨0, 6⟩) := by cbv
example : issue (parseItemFile "mod gen;") = some (.parse, .expected, ⟨4, 7⟩) := by cbv
example : issue (parseItemFile "mod m { mod n; };") = some (.parse, .expected, ⟨16, 17⟩) := by cbv

example : issue (parseItemFile "m!(;)") = some (.parse, .expected, ⟨5, 5⟩) := by cbv
example : issue (parseItemFile "m![] fn f() {}") = some (.parse, .expected, ⟨5, 7⟩) := by cbv
example : issue (parseItemFile "mod m { n![] }") = some (.parse, .expected, ⟨13, 13⟩) := by cbv
example : issue (parseItemFile "m!{};") = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue (parseItemFile "mod m { n!{}; }") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (parseItemFile "pub m!();") = some (.parse, .unsupported, ⟨0, 3⟩) := by cbv
example : issue (parseItemFile "mod m { pub(crate) n!{} }") = some (.parse, .unsupported, ⟨8, 18⟩) := by cbv
example : issue (parseItemFile "pub(in crate) m!{}") = some (.parse, .unsupported, ⟨0, 13⟩) := by cbv
example : issue (parseItemFile "m! x") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (parseItemFile "m!=();") = some (.parse, .expected, ⟨1, 3⟩) := by cbv
example : issue (parseItemFile "m!([)]") = some (.group, .mismatchedClose, ⟨4, 5⟩) := by cbv
example : issue (parseItemFile "crate: :m!();") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (parseItemFile "gen!();") = some (.parse, .expected, ⟨0, 3⟩) := by cbv
example : issue (parseItemFile "Self::m!();") = some (.parse, .expected, ⟨0, 4⟩) := by cbv
example : issue (parseItemFile "fn!();") = some (.parse, .expected, ⟨2, 3⟩) := by cbv
example : issue (parseItemFile "macro m() {}") = some (.parse, .expected, ⟨0, 5⟩) := by cbv
example : issue (parseItemFile "struct S { m!() }") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (parseItemFile "fn f() { m!(); }") = some (.parse, .expected, ⟨10, 11⟩) := by cbv
example : issue (parseItemFile "fn f() { let x = m!(); }") = some (.parse, .expected, ⟨18, 19⟩) := by cbv
example : issue (parseItemFile "mod m { n!{} #![a] }") = some (.parse, .unsupported, ⟨13, 18⟩) := by cbv

private def crateVisPath : SimplePath :=
  ⟨⟨12, 31⟩, none, ⟨⟨12, 17⟩, "crate"⟩,
    [⟨⟨17, 19⟩, ⟨⟨19, 24⟩, "r#gen"⟩⟩, ⟨⟨24, 26⟩, ⟨⟨26, 31⟩, "café"⟩⟩]⟩

#guard match parseItemFile "#[v] pub(in crate::r#gen::café) struct S;" with
  | .ok ⟨⟨0, 42⟩, [],
      [⟨⟨[_], some (.restrictedIn ⟨5, 8⟩ ⟨8, 9⟩ ⟨9, 11⟩
        ⟨⟨12, 31⟩, none, ⟨⟨12, 17⟩, "crate"⟩,
          [⟨⟨17, 19⟩, ⟨⟨19, 24⟩, "r#gen"⟩⟩, ⟨⟨24, 26⟩, ⟨⟨26, 31⟩, "café"⟩⟩]⟩ ⟨31, 32⟩)⟩,
        .structItem ⟨⟨33, 42⟩, ⟨33, 39⟩, ⟨⟨40, 41⟩, "S", false⟩, .unit ⟨41, 42⟩⟩⟩]⟩ => true
  | _ => false

example : itemPrefix "pub(in super::super) struct S; mod m;" = .ok
    (⟨⟨[], some (.restrictedIn ⟨0, 3⟩ ⟨3, 4⟩ ⟨4, 6⟩
        ⟨⟨7, 19⟩, none, ⟨⟨7, 12⟩, "super"⟩, [⟨⟨12, 14⟩, ⟨⟨14, 19⟩, "super"⟩⟩]⟩ ⟨19, 20⟩)⟩,
      .structItem ⟨⟨21, 30⟩, ⟨21, 27⟩, name 28 29 "S", .unit ⟨29, 30⟩⟩⟩,
      [.leaf ⟨31, 34⟩ (.word "mod"), .leaf ⟨35, 36⟩ (.word "m"),
        .leaf ⟨36, 37⟩ (.punct ';' .alone)]) := by cbv

-- Rust validation rejects visibility on enum variants and tuple fields.
example : parseItemFile "enum E { pub(in self) A(pub(in super) ()) }" = .ok
    ⟨⟨0, 43⟩, [],
      [⟨⟨[], none⟩, .enumItem ⟨⟨0, 43⟩, ⟨0, 4⟩, name 5 6 "E", ⟨7, 8⟩, ⟨42, 43⟩,
        [⟨⟨[], some (.restrictedIn ⟨9, 12⟩ ⟨12, 13⟩ ⟨13, 15⟩
            ⟨⟨16, 20⟩, none, ⟨⟨16, 20⟩, "self"⟩, []⟩ ⟨20, 21⟩)⟩,
          ⟨⟨22, 41⟩, name 22 23 "A", .tuple ⟨23, 24⟩ ⟨40, 41⟩
            [⟨⟨[], some (.restrictedIn ⟨24, 27⟩ ⟨27, 28⟩ ⟨28, 30⟩
                ⟨⟨31, 36⟩, none, ⟨⟨31, 36⟩, "super"⟩, []⟩ ⟨36, 37⟩)⟩,
              ⟨⟨38, 40⟩, .unit ⟨38, 40⟩, none⟩⟩], none⟩⟩]⟩⟩]⟩ := by cbv

example : issue (parseItemFile "pub(in) struct S;") = some (.parse, .expected, ⟨6, 6⟩) := by cbv
example : issue (parseItemFile "pub(in outer) struct S;") = some (.parse, .expected, ⟨7, 12⟩) := by cbv
example : issue (parseItemFile "pub(in ::crate) struct S;") = some (.parse, .expected, ⟨7, 8⟩) := by cbv
example : issue (parseItemFile "pub(in r#gen) struct S;") = some (.parse, .expected, ⟨7, 12⟩) := by cbv
example : issue (parseItemFile "pub(in crate: :m) struct S;") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (parseItemFile "pub(in crate::) struct S;") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseItemFile "pub(in crate extra) struct S;") = some (.parse, .expected, ⟨13, 18⟩) := by cbv
example : issue (parseItemFile "pub(in crate::gen) struct S;") = some (.parse, .expected, ⟨14, 17⟩) := by cbv
example : issue (parseItemFile "pub(in crate::r#self) struct S;") = some (.lex, .invalidLexeme, ⟨14, 20⟩) := by cbv
example : issue (parseItemFile "pub(in crate<T>) struct S;") = some (.parse, .expected, ⟨12, 13⟩) := by cbv

private def groupedIn (children : List TokenTree) (suffix : List TokenTree) : List TokenTree :=
  .leaf ⟨5, 8⟩ (.word "pub") ::
    .group .paren ⟨8, 9⟩ ⟨31, 32⟩ (.leaf ⟨9, 11⟩ (.word "in") :: children) :: suffix

example (suffix : List TokenTree) :
    Grammar.parseVisibilityPrefix
      (groupedIn [.leaf ⟨12, 17⟩ (.word "crate"),
        .leaf ⟨17, 18⟩ (.punct ':' .joint), .leaf ⟨18, 19⟩ (.punct ':' .alone),
        .leaf ⟨19, 24⟩ (.word "r#gen"),
        .leaf ⟨24, 25⟩ (.punct ':' .joint), .leaf ⟨25, 26⟩ (.punct ':' .alone),
        .leaf ⟨26, 31⟩ (.word "café")] suffix) =
      .ok (some (.restrictedIn ⟨5, 8⟩ ⟨8, 9⟩ ⟨9, 11⟩ crateVisPath ⟨31, 32⟩), suffix) :=
  Grammar.parseVisibilityPrefix_complete
    (.restrictedIn (.path (by decide) (.step (by cbv) (.step (by cbv) .nil))))

-- Adjacent spans alone are insufficient. The first separator token must be joint.
example (suffix : List TokenTree) :
    issue (Grammar.parseVisibilityPrefix
      (groupedIn [.leaf ⟨12, 17⟩ (.word "crate"),
        .leaf ⟨17, 18⟩ (.punct ':' .alone), .leaf ⟨18, 19⟩ (.punct ':' .alone),
        .leaf ⟨19, 31⟩ (.word "café")] suffix)) = some (.parse, .expected, ⟨17, 18⟩) := by cbv

-- No segment may come from the outer siblings after the closing delimiter.
example : issue (Grammar.parseVisibilityPrefix
      (groupedIn [.leaf ⟨12, 16⟩ (.word "self"),
        .leaf ⟨29, 30⟩ (.punct ':' .joint), .leaf ⟨30, 31⟩ (.punct ':' .alone)]
        [.leaf ⟨33, 38⟩ (.word "r#gen")])) = some (.parse, .expected, ⟨31, 31⟩) := by cbv

-- The proof identifies the same exact suffix and annotation spans used by the
-- item parser. The suffix is arbitrary.
example (suffix : List TokenTree) :
    Grammar.parseVisibilityPrefix
      (.leaf ⟨0, 3⟩ (.word "pub") ::
        .group .paren ⟨3, 4⟩ ⟨9, 10⟩ [.leaf ⟨4, 9⟩ (.word "crate")] :: suffix) =
      .ok (some (.restricted ⟨0, 3⟩ ⟨3, 4⟩ .crate ⟨4, 9⟩ ⟨9, 10⟩), suffix) :=
  Grammar.parseVisibilityPrefix_complete .crate

example (suffix : List TokenTree)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item)))
    (Contents : Nat → List TokenTree → List Attribute → List (Decorated Item) → Prop)
    (agree : ∀ eof children attrs items,
      parseContents eof children = .ok (attrs, items) ↔ Contents eof children attrs items)
    (empty : Contents 8 [] [] []) :
    Grammar.parseModuleBodyPrefix 99 parseContents (.group .brace ⟨7, 8⟩ ⟨8, 9⟩ [] :: suffix) =
      .ok (.inline ⟨7, 8⟩ ⟨8, 9⟩ [] [], suffix) :=
  (Grammar.parseModuleBodyPrefix_iff agree).mpr (.inline empty)

end Silmaril.Languages.Rust.Frontend
