module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi.Thms
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Thms
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import Silmaril.Languages.Rust.Grammar.ExternBlock.Thms
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Grammar.ExternBlock
meta import Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Standalone Rust extern-block parser regressions -/

namespace Silmaril.Languages.Rust.Grammar

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def blockPrefix (source : String) : Except Diagnostic (ExternBlock × List TokenTree) := do
  let stream ← grouped source
  parseExternBlockPrefix stream.eofByte stream.trees

private def typeAt (span : Span) (name : String) : Ty := .path span ⟨span, name, false⟩ []

example : blockPrefix ("/*é*/ unsafe extern \"C\" { safe fn r#safe(x: u8) -> u8; " ++
    "unsafe static mut COUNTER: *mut u8; static safe: [u8; 1]; fn f(); } next!{}") =
  .ok (⟨⟨7, 123⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 24⟩, "\"C\""⟩, ⟨25, 26⟩, ⟨122, 123⟩,
    [.declaration ⟨⟨27, 55⟩, [], some (.safe ⟨27, 31⟩),
        .function ⟨⟨32, 34⟩, ⟨⟨35, 41⟩, "safe", true⟩, ⟨41, 42⟩, ⟨47, 48⟩,
          [⟨⟨42, 47⟩, .named ⟨⟨42, 43⟩, "x", false⟩, ⟨43, 44⟩, typeAt ⟨45, 47⟩ "u8", none, []⟩],
          some (⟨49, 51⟩, .path ⟨52, 54⟩ ⟨⟨52, 54⟩, "u8", false⟩ []), none, none, none⟩, ⟨54, 55⟩, none⟩,
     .declaration ⟨⟨56, 91⟩, [], some (.«unsafe» ⟨56, 62⟩),
        .static ⟨63, 69⟩ (some ⟨70, 73⟩) ⟨⟨74, 81⟩, "COUNTER", false⟩ ⟨81, 82⟩
          (.rawPtr ⟨83, 90⟩ ⟨83, 84⟩ ⟨84, 87⟩ .mutable (.path ⟨88, 90⟩ ⟨⟨88, 90⟩, "u8", false⟩ [])),
        ⟨90, 91⟩, none⟩,
     .declaration ⟨⟨92, 113⟩, [], none,
        .static ⟨92, 98⟩ none ⟨⟨99, 103⟩, "safe", false⟩ ⟨103, 104⟩
          (.array ⟨105, 112⟩ ⟨105, 106⟩ (.path ⟨106, 108⟩ ⟨⟨106, 108⟩, "u8", false⟩ [])
            ⟨108, 109⟩ ⟨110, 111⟩ "1" ⟨111, 112⟩), ⟨112, 113⟩, none⟩,
     .declaration ⟨⟨114, 121⟩, [], none,
        .function ⟨⟨114, 116⟩, ⟨⟨117, 118⟩, "f", false⟩, ⟨118, 119⟩, ⟨119, 120⟩, [], none, none, none, none⟩,
        ⟨120, 121⟩, none⟩], []⟩,
    [.leaf ⟨124, 128⟩ (.word "next"), .leaf ⟨128, 129⟩ (.punct '!' .alone),
      .group .brace ⟨129, 130⟩ ⟨130, 131⟩ []]) := by cbv

example : blockPrefix "unsafe extern {}" =
  .ok (⟨⟨0, 16⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨15, 16⟩, [], []⟩, []) := by cbv

example : blockPrefix "unsafe extern { # /*x*/ ! [allow(dead_code)] } next!{}" =
  .ok (⟨⟨0, 46⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨45, 46⟩, [],
    [⟨⟨16, 44⟩, ⟨16, 17⟩, .inner ⟨24, 25⟩, ⟨26, 27⟩, ⟨43, 44⟩, none,
      ⟨⟨27, 32⟩, none, ⟨⟨27, 32⟩, "allow"⟩, []⟩,
      .delimited .paren ⟨32, 33⟩ ⟨42, 43⟩ [.leaf ⟨33, 42⟩ (.word "dead_code")]⟩]⟩,
    [.leaf ⟨47, 51⟩ (.word "next"), .leaf ⟨51, 52⟩ (.punct '!' .alone),
      .group .brace ⟨52, 53⟩ ⟨53, 54⟩ []]) := by cbv

example : blockPrefix
      "/*é*/ unsafe extern \"C\" { pub safe fn f(_: u8, r#mut: u16, _: *const u8,) -> (); fn g(); } next!{}" =
    .ok (⟨⟨7, 91⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 24⟩, "\"C\""⟩, ⟨25, 26⟩, ⟨90, 91⟩,
      [.declaration ⟨⟨31, 81⟩, [], some (.safe ⟨31, 35⟩),
        .function ⟨⟨36, 38⟩, ⟨⟨39, 40⟩, "f", false⟩, ⟨40, 41⟩, ⟨73, 74⟩,
          [⟨⟨41, 46⟩, .wildcard ⟨41, 42⟩, ⟨42, 43⟩, typeAt ⟨44, 46⟩ "u8", some ⟨46, 47⟩, []⟩,
           ⟨⟨48, 58⟩, .named ⟨⟨48, 53⟩, "mut", true⟩, ⟨53, 54⟩, typeAt ⟨55, 58⟩ "u16", some ⟨58, 59⟩, []⟩,
           ⟨⟨60, 72⟩, .wildcard ⟨60, 61⟩, ⟨61, 62⟩,
             .rawPtr ⟨63, 72⟩ ⟨63, 64⟩ ⟨64, 69⟩ .immutable (typeAt ⟨70, 72⟩ "u8"), some ⟨72, 73⟩, []⟩],
          some (⟨75, 77⟩, .unit ⟨78, 80⟩), none, none, none⟩, ⟨80, 81⟩, some (.pub ⟨27, 30⟩)⟩,
       .declaration ⟨⟨82, 89⟩, [], none, .function ⟨⟨82, 84⟩, ⟨⟨85, 86⟩, "g", false⟩, ⟨86, 87⟩, ⟨87, 88⟩, [], none, none, none, none⟩,
         ⟨88, 89⟩, none⟩], []⟩,
      [.leaf ⟨92, 96⟩ (.word "next"), .leaf ⟨96, 97⟩ (.punct '!' .alone),
        .group .brace ⟨97, 98⟩ ⟨98, 99⟩ []]) := by cbv

example : blockPrefix
    "/*é*/ unsafe extern r##\"C-unwind\"## { pub safe fn f(x: i32, _: i32, ...,); fn g(); } next!{}" =
  .ok (⟨⟨7, 85⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 36⟩, "r##\"C-unwind\"##"⟩, ⟨37, 38⟩, ⟨84, 85⟩,
    [.declaration ⟨⟨43, 75⟩, [], some (.safe ⟨43, 47⟩),
      .function ⟨⟨48, 50⟩, ⟨⟨51, 52⟩, "f", false⟩, ⟨52, 53⟩, ⟨73, 74⟩,
        [⟨⟨53, 59⟩, .named ⟨⟨53, 54⟩, "x", false⟩, ⟨54, 55⟩, typeAt ⟨56, 59⟩ "i32", some ⟨59, 60⟩, []⟩,
         ⟨⟨61, 67⟩, .wildcard ⟨61, 62⟩, ⟨62, 63⟩, typeAt ⟨64, 67⟩ "i32", some ⟨67, 68⟩, []⟩],
        none, some ⟨⟨69, 70⟩, ⟨70, 71⟩, ⟨71, 72⟩, some ⟨72, 73⟩, none, []⟩, none, none⟩,
      ⟨74, 75⟩, some (.pub ⟨39, 42⟩)⟩,
     .declaration ⟨⟨76, 83⟩, [], none, .function ⟨⟨76, 78⟩, ⟨⟨79, 80⟩, "g", false⟩, ⟨80, 81⟩, ⟨81, 82⟩, [], none, none, none, none⟩,
      ⟨82, 83⟩, none⟩], []⟩,
    [.leaf ⟨86, 90⟩ (.word "next"), .leaf ⟨90, 91⟩ (.punct '!' .alone),
      .group .brace ⟨91, 92⟩ ⟨92, 93⟩ []]) := by cbv

example : blockPrefix "/*é*/ unsafe extern r#\"C\"# { fn f(...,); fn g(x: i32, r#mut: ...); } next!{}" =
  .ok (⟨⟨7, 69⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 27⟩, "r#\"C\"#"⟩, ⟨28, 29⟩, ⟨68, 69⟩,
    [.declaration ⟨⟨30, 41⟩, [], none, .function ⟨⟨30, 32⟩, ⟨⟨33, 34⟩, "f", false⟩, ⟨34, 35⟩, ⟨39, 40⟩,
      [], none, some ⟨⟨35, 36⟩, ⟨36, 37⟩, ⟨37, 38⟩, some ⟨38, 39⟩, none, []⟩, none, none⟩, ⟨40, 41⟩, none⟩,
     .declaration ⟨⟨42, 67⟩, [], none, .function ⟨⟨42, 44⟩, ⟨⟨45, 46⟩, "g", false⟩, ⟨46, 47⟩, ⟨65, 66⟩,
      [⟨⟨47, 53⟩, .named ⟨⟨47, 48⟩, "x", false⟩, ⟨48, 49⟩, typeAt ⟨50, 53⟩ "i32", some ⟨53, 54⟩, []⟩],
      none, some ⟨⟨62, 63⟩, ⟨63, 64⟩, ⟨64, 65⟩, none, some ⟨.named ⟨⟨55, 60⟩, "mut", true⟩, ⟨60, 61⟩⟩, []⟩, none, none⟩,
      ⟨66, 67⟩, none⟩], []⟩,
    [.leaf ⟨70, 74⟩ (.word "next"), .leaf ⟨74, 75⟩ (.punct '!' .alone),
      .group .brace ⟨75, 76⟩ ⟨76, 77⟩ []]) := by cbv

example : (ForeignVariadic.mk ⟨62, 63⟩ ⟨63, 64⟩ ⟨64, 65⟩ none
    (some ⟨.named ⟨⟨55, 60⟩, "mut", true⟩, ⟨60, 61⟩⟩) []).span = ⟨55, 65⟩ := rfl

private def parameterAttr (start : Nat) (spelling : String) : Attribute :=
  ⟨⟨start, start + 4⟩, ⟨start, start + 1⟩, .outer, ⟨start + 1, start + 2⟩,
    ⟨start + 3, start + 4⟩, none,
    ⟨⟨start + 2, start + 3⟩, none, ⟨⟨start + 2, start + 3⟩, spelling⟩, []⟩, .bare⟩

example : blockPrefix ("/*é*/ unsafe extern \"C\" { fn f(#[a] #[b] r#type: u8, #[c] _: ...,); " ++
      "fn g(); } next") =
  .ok (⟨⟨7, 78⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 24⟩, "\"C\""⟩, ⟨25, 26⟩, ⟨77, 78⟩,
    [.declaration ⟨⟨27, 68⟩, [], none,
      .function ⟨⟨27, 29⟩, ⟨⟨30, 31⟩, "f", false⟩, ⟨31, 32⟩, ⟨66, 67⟩,
        [⟨⟨42, 52⟩, .named ⟨⟨42, 48⟩, "type", true⟩, ⟨48, 49⟩, typeAt ⟨50, 52⟩ "u8",
          some ⟨52, 53⟩, [parameterAttr 32 "a", parameterAttr 37 "b"]⟩],
        none, some ⟨⟨62, 63⟩, ⟨63, 64⟩, ⟨64, 65⟩, some ⟨65, 66⟩,
          some ⟨.wildcard ⟨59, 60⟩, ⟨60, 61⟩⟩, [parameterAttr 54 "c"]⟩, none, none⟩, ⟨67, 68⟩, none⟩,
     .declaration ⟨⟨69, 76⟩, [], none,
       .function ⟨⟨69, 71⟩, ⟨⟨72, 73⟩, "g", false⟩, ⟨73, 74⟩, ⟨74, 75⟩, [], none, none, none, none⟩,
       ⟨75, 76⟩, none⟩], []⟩, [.leaf ⟨79, 83⟩ (.word "next")]) := by cbv

#guard ["", " \"C\"", " r#\"C\"#", " \"C-unwind\"", " r##\"C-unwind\"##"].all fun abi =>
  [("", 0), ("x: i32, ", 1)].all fun (fixed, count) =>
  [("", false), ("safe: ", true), ("_: ", true), ("r#x: ", true)].all fun (binder, hasBinder) =>
  [("", false), (",", true)].all fun (comma, hasComma) =>
    match blockPrefix ("unsafe extern" ++ abi ++ " { fn f(" ++ fixed ++ binder ++ "..." ++ comma ++ "); }") with
    | .ok (⟨_, _, _, _, _, _, [.declaration ⟨_, _, _, .function header, _, _⟩], []⟩, []) =>
      header.params.length == count && (header.variadic.any fun marker =>
        marker.binder.isSome == hasBinder && marker.commaSpan.isSome == hasComma)
    | _ => false

#guard ["", " \"C\"", " r\"C\"", " r#\"C\"#", " \"C-unwind\"", " r##\"C-unwind\"##"].all fun abi =>
  match blockPrefix ("unsafe extern" ++ abi ++ " { fn f(x: i32, ...) -> i32; }") with
  | .ok (⟨_, _, _, _, _, _, [.declaration ⟨_, _, _, .function header, _, _⟩], []⟩, []) =>
    header.variadic.any fun marker => marker.span == ⟨29 + abi.utf8ByteSize, 32 + abi.utf8ByteSize⟩ &&
      marker.commaSpan.isNone && header.returnType.isSome
  | _ => false

#guard ["\"system\"", "\"x-未知\"", "\"\\x43\"", "r\"C\"", "r##\"C\"#\"##"].all fun spelling =>
  match blockPrefix ("unsafe extern " ++ spelling ++ " {}") with
  | .ok (⟨_, _, _, some abi, _, _, [], []⟩, []) =>
    abi.spelling == spelling && abi.span == ⟨14, 14 + spelling.utf8ByteSize⟩
  | _ => false

#guard match blockPrefix "unsafe extern { #[a] /// doc\n safe static X: u8; }" with
  | .ok (⟨_, _, _, none, _, _, [.declaration ⟨span, [attr, doc], some (.safe qualifier), .static .., semi, none⟩], []⟩, []) =>
    attr.path.head.spelling == "a" && attr.span == ⟨16, 20⟩ &&
    doc.path.head.spelling == "doc" && doc.span == ⟨21, 28⟩ &&
    span == ⟨30, 48⟩ && qualifier == ⟨30, 34⟩ && semi == ⟨47, 48⟩
  | _ => false

#guard match blockPrefix "unsafe extern { unsafe fn safe(); safe static mut r#unsafe: Unknown; }" with
  | .ok (⟨_, _, _, none, _, _,
      [.declaration ⟨_, [], some (.«unsafe» _), .function header, _, none⟩,
       .declaration ⟨_, [], some (.safe _), .static _ (some _) name _ (.path _ ty []), _, none⟩], []⟩, []) =>
    header.name.text == "safe" && !header.name.raw &&
    name.text == "unsafe" && name.raw && ty.text == "Unknown"
  | _ => false

private def failsAt (source : String) (code : ErrorCode) (span : Span) : Bool :=
  match blockPrefix source with
  | .error d => d.phase == .parse && d.code == code && d.span == span
  | .ok _ => false

-- Child EOF comes from each closing delimiter, including the function's parameter group.
#guard failsAt "unsafe extern { fn f() } next" .expected ⟨23, 23⟩
#guard failsAt "unsafe extern { static X: } next" .expected ⟨26, 26⟩
#guard failsAt "unsafe extern { static X: u8 } next" .expected ⟨29, 29⟩
#guard failsAt "unsafe extern { fn f(x:) ; } next" .expected ⟨23, 23⟩
#guard failsAt "unsafe extern { fn f(_:); } next" .expected ⟨23, 23⟩
#guard failsAt "unsafe extern { safe } next" .expected ⟨21, 21⟩
#guard failsAt "unsafe extern \"C\"" .expected ⟨17, 17⟩

#guard failsAt "unsafe extern \"C\"suffix {}" .unsupported ⟨14, 23⟩
#guard failsAt "unsafe extern r##\"C\"##suffix {}" .unsupported ⟨14, 28⟩
#guard failsAt "unsafe extern { fn f() {} } next" .unsupported ⟨23, 25⟩
#guard failsAt "unsafe extern { static X: u8 = 0; }" .expected ⟨29, 30⟩
#guard failsAt "unsafe extern { static X::u8; }" .expected ⟨24, 25⟩
#guard failsAt "unsafe extern { fn f(mut x: u8); }" .unsupported ⟨21, 26⟩
#guard failsAt "unsafe extern { fn f(_::u8); } next" .expected ⟨22, 23⟩
#guard failsAt "unsafe extern { fn f(_: u8 _: u8); }" .expected ⟨27, 28⟩
#guard failsAt "unsafe extern { fn f(_: u8,,); }" .expected ⟨27, 28⟩
#guard failsAt "unsafe extern { fn f(_: u8) - > (); }" .expected ⟨28, 29⟩
#guard failsAt "unsafe extern { fn f(_: u8) {} }" .unsupported ⟨28, 30⟩
#guard failsAt "unsafe extern { fn f(x: u8, _: u8, r#x: u16); }" .expected ⟨35, 38⟩
#guard failsAt "unsafe extern \"Rust\" { fn f(x: i32, ...); }" .unsupported ⟨36, 39⟩
#guard failsAt "unsafe extern \"C\" { fn f(x: i32, .. .); }" .expected ⟨33, 34⟩
#guard failsAt "unsafe extern { #! } next" .expected ⟨19, 19⟩
#guard failsAt "unsafe extern { #![] } next" .expected ⟨19, 19⟩
#guard failsAt "unsafe extern { #[a] #![b] fn f(); } next" .unsupported ⟨21, 26⟩
#guard failsAt "unsafe extern { fn f(); #![a] } next" .unsupported ⟨24, 29⟩
#guard failsAt "unsafe extern { #![a] #[b] } next" .expected ⟨27, 27⟩
#guard failsAt "unsafe extern { m!() } next" .expected ⟨21, 21⟩
#guard failsAt "unsafe extern { m![] fn tail(); } next" .expected ⟨21, 23⟩
#guard failsAt "unsafe extern { m!{}; fn tail(); } next" .expected ⟨20, 21⟩
#guard failsAt "unsafe extern { #[a] pub(in crate::m) m!(); } next" .unsupported ⟨21, 37⟩
#guard failsAt "unsafe extern { m!(); #![b] fn f(); } next" .unsupported ⟨22, 27⟩
#guard failsAt "unsafe extern { fn f(x: u8, #[a]); } next" .expected ⟨32, 32⟩
#guard failsAt "unsafe extern { fn f(#![a] _: u8); } next" .unsupported ⟨21, 26⟩
#guard failsAt "unsafe extern { fn f(#[a] mut x: u8); } next" .unsupported ⟨26, 31⟩
#guard failsAt "unsafe extern \"Rust\" { fn f(#[a] _: ...); } next" .unsupported ⟨33, 39⟩

private def isParseError (source : String) : Bool :=
  match blockPrefix source with
  | .error d => d.phase == .parse
  | .ok _ => false

#guard [
  "extern {}", "r#unsafe extern {}", "unsafe r#extern {}", "unsafe extern ()", "unsafe extern [fn f();]",
  "unsafe extern b\"C\" {}", "unsafe extern c\"C\" {}", "unsafe extern 123 {}",
  "unsafe extern crate core;", "unsafe extern \"C\" fn f() {}", "unsafe { extern {} }",
  "unsafe extern { ; }", "unsafe extern { fn f(); ; }", "unsafe extern { fn f() { return; } }",
  "unsafe extern { static X u8; }", "unsafe extern { static r#mut X: u8; }",
  "unsafe extern { r#safe fn f(); }", "unsafe extern { r#unsafe static X: u8; }",
  "unsafe extern { safe unsafe fn f(); }", "unsafe extern { unsafe safe static X: u8; }",
  "unsafe extern { r#fn f(); }", "unsafe extern { r#static X: u8; }",
  "unsafe extern { const fn f(); }", "unsafe extern { async fn f(); }",
  "unsafe extern { extern \"C\" fn f(); }", "unsafe extern { fn f(_); }",
  "unsafe extern { fn f(mut _: u8); }", "unsafe extern { fn f(&self); }",
  "unsafe extern { fn f(ref x: u8); }", "unsafe extern { fn f((x, _): (u8, u8)); }",
  "unsafe extern { fn f(Some(x): Option<u8>); }", "unsafe extern { fn f(_: #[a] u8); }",
  "unsafe extern { fn f<T>(x: T); }", "unsafe extern { fn f() where u8: Copy + Send; }",
  "unsafe extern { type Opaque; }",
  "unsafe extern { declare!() }", "unsafe extern { pub(crate) declare!(); }",
  "unsafe extern { m![];; }", "unsafe extern { m!; }", "unsafe extern { m!=(); }",
  "unsafe extern { safe m!(); }", "unsafe extern { unsafe m!(); }",
  "unsafe extern { ::m: :r#type!{} }", "unsafe extern { macro_rules! m { () => {} } }",
  "unsafe extern { #!(a) fn f(); }", "unsafe extern { #![a] type T; }",
  "unsafe extern { #[a] }", "#[a] unsafe extern {}"].all isParseError

#guard ["mut args: ...", "mut _: ...", "mut: ...", "ref args: ...", "self: ...", "gen: ...",
  "(x, _): ...", "args: #[a] ...", "args::...", "args: .. .", "args: ./**/..", "args: ....",
  "args: ..., x: i32", "args: ..., more: ...", "x: i32, ..., args: ...", "x: i32 args: ...", "x: i32, . . .",
  "x: i32, . ..", "x: i32, ./**/..", "x: i32, ....", "x: i32 ...", "x: i32, ..., y: i32",
  "x: i32, ..., ...", "x: i32, ...,,", "x: i32,, ..."].all fun params =>
  isParseError ("unsafe extern \"C\" { fn f(" ++ params ++ "); } next")

#guard ["#[a] . . .", "#[a] ..., x: u8", "#[a] ..., #[b] _: ...", "#[a] mut args: ...",
  "x #[a]: u8", "_: #[a] u8", "args: #[a] ...", "#[] _: u8"].all fun params =>
  isParseError ("unsafe extern \"C\" { fn f(" ++ params ++ "); } next")

#guard isParseError "unsafe extern \"Rust\" { fn f(#[cfg(any())] ...); }"

#guard ["\"system\"", "\"stdcall\"", "\"sysv64\"", "\"\\u{052}ust\"", "r#\"\\x43\"#",
    "r#\"Rust\"#", "\"unknown\""].all fun abi =>
  ["x: i32, ...", "...", "x: i32, args: ...", "r#mut: ...,"].all fun params =>
    isParseError ("unsafe extern " ++ abi ++ " { fn f(" ++ params ++ "); }")

#guard match blockPrefix "unsafe extern \"Rust\" { fn f(x: i32,); }" with
  | .ok (⟨_, _, _, _, _, _, [.declaration ⟨_, _, _, .function header, _, _⟩], []⟩, []) =>
    header.variadic.isNone && header.params.any (·.commaSpan.isSome)
  | _ => false

#guard ["\"\\x43\"", "\"\\u{43}\"", "\"C\\u{2D}unwind\"", "\"\\x63de\\u{63}l\"",
    "r#\"cdecl\"#", "\"cdecl-unwind\"", "r#\"cdecl-unwind\"#",
    "\"\\u{0_043_}\\\n \t\\x2dunwind\"", "\"c\\\r\n \tdecl\\u{00002D}unwind\""].all fun abi =>
  ["x: i32, args: ...,", "...", "x: i32"].all fun params =>
    match blockPrefix ("/*é*/ unsafe extern " ++ abi ++ " { fn f(" ++ params ++ "); } next") with
    | .ok (⟨_, _, _, some written, _, _, [.declaration ⟨_, _, _, .function header, _, _⟩], []⟩, [.leaf _ (.word "next")]) =>
      written.spelling == abi && written.span == ⟨21, 21 + abi.utf8ByteSize⟩ &&
        header.variadic.isSome == (params != "x: i32")
    | _ => false

#guard ["\"\\x4G\"", "\"\\x4\"", "\"\\xC3\"", "\"\\u{D800}\"", "\"\\q\""].all fun abi =>
  match blockPrefix ("unsafe extern " ++ abi ++ " { fn f(...); }") with
  | .error d => d.phase == .lex && d.code == .invalidLexeme
  | _ => false

private def composedAbi := "\"\\u{0_043_}\\\n \t\\x2dunwind\""

-- No change to member ordering, semicolon ownership or outer siblings after decoding.
#guard match blockPrefix ("unsafe extern " ++ composedAbi ++ " { fn f(...); static X: u8; } next") with
  | .ok (block, [.leaf suffix (.word "next")]) =>
    match block.abi, block.members with
    | some abi, [.declaration f, .declaration x] =>
      abi.spelling == composedAbi && abi.span == ⟨14, 14 + composedAbi.utf8ByteSize⟩ &&
        f.semiSpan == ⟨52, 53⟩ && x.semiSpan == ⟨66, 67⟩ && suffix == ⟨70, 74⟩
    | _, _ => false
  | _ => false

private def correspondenceSource := "unsafe extern r#\"C\"# { pub(crate) safe fn f(_: u8,); } z"

private def correspondenceBlock : ExternBlock :=
  ⟨⟨0, 54⟩, ⟨0, 6⟩, ⟨7, 13⟩, some ⟨⟨14, 20⟩, "r#\"C\"#"⟩, ⟨21, 22⟩, ⟨53, 54⟩,
    [.declaration ⟨⟨34, 52⟩, [], some (.safe ⟨34, 38⟩),
      .function ⟨⟨39, 41⟩, ⟨⟨42, 43⟩, "f", false⟩, ⟨43, 44⟩, ⟨50, 51⟩,
        [⟨⟨44, 49⟩, .wildcard ⟨44, 45⟩, ⟨45, 46⟩, typeAt ⟨47, 49⟩ "u8", some ⟨49, 50⟩, []⟩], none, none, none, none⟩, ⟨51, 52⟩,
      some (.restricted ⟨23, 26⟩ ⟨26, 27⟩ .crate ⟨27, 32⟩ ⟨32, 33⟩)⟩], []⟩

private def correspondenceRest : List TokenTree := [.leaf ⟨55, 56⟩ (.word "z")]

private theorem correspondenceParse :
    blockPrefix correspondenceSource = .ok (correspondenceBlock, correspondenceRest) := by cbv

example : match grouped correspondenceSource with
    | .error _ => False
    | .ok stream => ExternBlockPrefix productionForeignMemberGrammar stream.trees
        correspondenceBlock correspondenceRest := by
  have parsed := correspondenceParse
  unfold blockPrefix at parsed
  cases sourceResult : grouped correspondenceSource with
  | error => simp [sourceResult, bind, Except.bind] at parsed
  | ok stream =>
    apply parseExternBlockPrefix_sound (eofByte := stream.eofByte)
    simpa [sourceResult, bind, Except.bind] using parsed

-- Completeness on an empty body stops immediately before the empty member sequence.
example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .leaf ⟨14, 17⟩ (.literal .string "\"C\"") :: .group .brace ⟨18, 19⟩ ⟨19, 20⟩ [] :: rest) =
      .ok (⟨⟨0, 20⟩, ⟨0, 6⟩, ⟨7, 13⟩, some ⟨⟨14, 17⟩, "\"C\""⟩,
        ⟨18, 19⟩, ⟨19, 20⟩, [], []⟩, rest) := by
  apply parseExternBlockPrefix_complete
  exact .block (.ordinary (by cbv)) supportsForeignVariadicAbi_iff (.stop (by simp)) .nil

private def innerTokens : List TokenTree :=
  [.leaf ⟨16, 17⟩ (.punct '#' .joint), .leaf ⟨17, 18⟩ (.punct '!' .alone),
    .group .bracket ⟨18, 19⟩ ⟨20, 21⟩ [.leaf ⟨19, 20⟩ (.word "a")]]

private def innerAttr : Attribute :=
  ⟨⟨16, 21⟩, ⟨16, 17⟩, .inner ⟨17, 18⟩, ⟨18, 19⟩, ⟨20, 21⟩, none,
    ⟨⟨19, 20⟩, none, ⟨⟨19, 20⟩, "a"⟩, []⟩, .bare⟩

private def bracketMacro : ForeignMacroInvocation :=
  ⟨[⟨⟨22, 26⟩, ⟨22, 23⟩, .outer, ⟨23, 24⟩, ⟨25, 26⟩, none,
     ⟨⟨24, 25⟩, none, ⟨⟨24, 25⟩, "b"⟩, []⟩, .bare⟩],
   ⟨⟨27, 53⟩, ⟨⟨27, 38⟩, some ⟨27, 29⟩, ⟨⟨29, 30⟩, "m"⟩, [⟨⟨30, 32⟩, ⟨⟨32, 38⟩, "r#type"⟩⟩]⟩,
    ⟨38, 39⟩, ⟨.bracket, ⟨39, 40⟩, ⟨52, 53⟩,
      [.leaf ⟨40, 47⟩ (.literal .rawString "r#\"β\"#"), .leaf ⟨47, 48⟩ (.punct ',' .alone),
       .group .brace ⟨49, 50⟩ ⟨51, 52⟩ [.leaf ⟨50, 51⟩ (.word "x")]]⟩⟩, some ⟨53, 54⟩⟩

example : bracketMacro.span = ⟨27, 54⟩ := rfl

example : blockPrefix "unsafe extern { #![a] #[b] ::m::r#type![r#\"β\"#, {x}]; safe!{} fn f(); } next" =
  .ok (⟨⟨0, 72⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨71, 72⟩,
    [.macroInvocation bracketMacro,
     .macroInvocation ⟨[], ⟨⟨55, 62⟩, ⟨⟨55, 59⟩, none, ⟨⟨55, 59⟩, "safe"⟩, []⟩,
       ⟨59, 60⟩, ⟨.brace, ⟨60, 61⟩, ⟨61, 62⟩, []⟩⟩, none⟩,
     .declaration ⟨⟨63, 70⟩, [], none,
       .function ⟨⟨63, 65⟩, ⟨⟨66, 67⟩, "f", false⟩, ⟨67, 68⟩, ⟨68, 69⟩, [], none, none, none, none⟩,
       ⟨69, 70⟩, none⟩], [innerAttr]⟩, [.leaf ⟨73, 77⟩ (.word "next")]) := by cbv

private def macroBody : List TokenTree :=
  [.leaf ⟨16, 17⟩ (.word "m"), .leaf ⟨17, 18⟩ (.punct '!' .alone),
   .group .bracket ⟨18, 19⟩ ⟨19, 20⟩ [], .leaf ⟨20, 21⟩ (.punct ';' .alone)]

private def simpleMacro : MacroInvocation :=
  ⟨⟨16, 20⟩, ⟨⟨16, 17⟩, none, ⟨⟨16, 17⟩, "m"⟩, []⟩,
    ⟨17, 18⟩, ⟨.bracket, ⟨18, 19⟩, ⟨19, 20⟩, []⟩⟩

example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨22, 23⟩ macroBody :: rest) =
      .ok (⟨⟨0, 23⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨22, 23⟩,
        [.macroInvocation ⟨[], simpleMacro, some ⟨20, 21⟩⟩], []⟩, rest) := by
  have written : BareMacroInvocationPrefix macroBody simpleMacro [.leaf ⟨20, 21⟩ (.punct ';' .alone)] :=
    .invocation (.path (.omitted (by rintro ⟨_, _, h⟩; cases h))
      (.plain (by decide) (by decide) (by decide) (by decide))
      (.stop (by rintro ⟨_, _, h⟩; cases h)))
  have member : ForeignMemberPrefix productionForeignMemberGrammar true 22 macroBody
      (.macroInvocation ⟨[], simpleMacro, some ⟨20, 21⟩⟩) [] :=
    .macroInvocation (by cbv) (.omitted (by simp [macroBody])) written .bracket
  exact parseExternBlockPrefix_complete (.block .omitted supportsForeignVariadicAbi_iff
    (.stop (by rintro ⟨_, _, _, _, _, h⟩; unfold macroBody at h; cases h)) (.cons member .nil))

example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨22, 23⟩ innerTokens :: rest) =
      .ok (⟨⟨0, 23⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨22, 23⟩, [], [innerAttr]⟩, rest) := by
  have attributes : ExternInnerAttrs 22 innerTokens [innerAttr] [] :=
    .cons (by cbv) (.stop (by simp))
  exact parseExternBlockPrefix_complete (.block .omitted supportsForeignVariadicAbi_iff attributes .nil)

private def markerTokens : List TokenTree :=
  [.leaf ⟨28, 29⟩ (.punct '.' .joint), .leaf ⟨29, 30⟩ (.punct '.' .joint),
    .leaf ⟨30, 31⟩ (.punct '.' .joint), .leaf ⟨31, 32⟩ (.punct ',' .alone)]

private def publicFnChildren : List TokenTree :=
  .leaf ⟨25, 26⟩ (.word "_") :: .leaf ⟨26, 27⟩ (.punct ':' .alone) :: markerTokens

private def publicFnTokens : List TokenTree :=
  [.leaf ⟨20, 22⟩ (.word "fn"), .leaf ⟨23, 24⟩ (.word "f"),
    .group .paren ⟨24, 25⟩ ⟨32, 33⟩ publicFnChildren, .leaf ⟨33, 34⟩ (.punct ';' .alone)]

private def publicFn : ForeignFnHeader :=
  ⟨⟨20, 22⟩, ⟨⟨23, 24⟩, "f", false⟩, ⟨24, 25⟩, ⟨32, 33⟩, [], none,
    some ⟨⟨28, 29⟩, ⟨29, 30⟩, ⟨30, 31⟩, some ⟨31, 32⟩, some ⟨.wildcard ⟨25, 26⟩, ⟨26, 27⟩⟩, []⟩, none, none⟩

example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨35, 36⟩ (.leaf ⟨16, 19⟩ (.word "pub") :: publicFnTokens) :: rest) =
      .ok (⟨⟨0, 36⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨35, 36⟩,
        [.declaration ⟨⟨20, 34⟩, [], none, .function publicFn, ⟨33, 34⟩, some (.pub ⟨16, 19⟩)⟩], []⟩, rest) := by
  have visibility : VisibilityPrefix (.leaf ⟨16, 19⟩ (.word "pub") :: publicFnTokens)
      (some (.pub ⟨16, 19⟩)) publicFnTokens := .bare (by intro _ _ _ _ h; cases h)
  have parameters : ForeignParams productionForeignMemberGrammar 32 publicFnChildren.length
      [] publicFnChildren publicFn.params publicFn.variadic :=
    .variadic (by cbv) (.named .wildcard .trailingComma)
  have declaration : ForeignDeclarationPrefix productionForeignMemberGrammar true 35 publicFnTokens
      (.function publicFn) ⟨33, 34⟩ [] :=
    .function (by cbv) (.omitted rfl) parameters (Or.inr rfl)
      (.omitted (by intro _ _ _ h; cases h)) (.omitted (by intro _ _ h; cases h))
  apply parseExternBlockPrefix_complete
  exact .block .omitted supportsForeignVariadicAbi_iff
    (.stop (by rintro ⟨_, _, _, _, _, h⟩; cases h))
    (.cons (.declaration (.item (qualifier := []) (by cbv) visibility .omitted declaration)) .nil)

private def attributedMarkerChildren : List TokenTree :=
  [.leaf ⟨21, 22⟩ (.punct '#' .alone),
   .group .bracket ⟨22, 23⟩ ⟨24, 25⟩ [.leaf ⟨23, 24⟩ (.word "a")],
   .leaf ⟨26, 27⟩ (.word "_"), .leaf ⟨27, 28⟩ (.punct ':' .alone),
   .leaf ⟨29, 30⟩ (.punct '.' .joint), .leaf ⟨30, 31⟩ (.punct '.' .joint),
   .leaf ⟨31, 32⟩ (.punct '.' .joint), .leaf ⟨32, 33⟩ (.punct ',' .alone)]

private def attributedMarkerHeader : ForeignFnHeader :=
  ⟨⟨16, 18⟩, ⟨⟨19, 20⟩, "f", false⟩, ⟨20, 21⟩, ⟨33, 34⟩, [], none,
    some ⟨⟨29, 30⟩, ⟨30, 31⟩, ⟨31, 32⟩, some ⟨32, 33⟩, some ⟨.wildcard ⟨26, 27⟩, ⟨27, 28⟩⟩,
      [parameterAttr 21 "a"]⟩, none, none⟩

private def attributedMarkerMember : List TokenTree :=
  [.leaf ⟨16, 18⟩ (.word "fn"), .leaf ⟨19, 20⟩ (.word "f"),
   .group .paren ⟨20, 21⟩ ⟨33, 34⟩ attributedMarkerChildren, .leaf ⟨34, 35⟩ (.punct ';' .alone)]

example (eof : Nat) (siblings : List TokenTree) :
    parseExternBlockPrefix eof
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨36, 37⟩ attributedMarkerMember :: siblings) =
      .ok (⟨⟨0, 37⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨36, 37⟩,
        [.declaration ⟨⟨16, 35⟩, [], none, .function attributedMarkerHeader, ⟨34, 35⟩, none⟩], []⟩, siblings) := by
  have params : ForeignParams productionForeignMemberGrammar 33 attributedMarkerChildren.length
      [] attributedMarkerChildren attributedMarkerHeader.params attributedMarkerHeader.variadic :=
    .variadic (by cbv) (.named .wildcard .trailingComma)
  have declaration : ForeignDeclarationPrefix productionForeignMemberGrammar true 36 attributedMarkerMember
      (.function attributedMarkerHeader) ⟨34, 35⟩ [] :=
    .function (by cbv) (.omitted rfl) params (Or.inr rfl)
      (.omitted (by intro _ _ _ h; cases h)) (.omitted (by intro _ _ h; cases h))
  apply parseExternBlockPrefix_complete
  exact .block .omitted supportsForeignVariadicAbi_iff
    (.stop (by rintro ⟨_, _, _, _, _, h⟩; cases h))
    (.cons (.declaration (.item (qualifier := []) (by cbv) (.omitted (by simp [attributedMarkerMember]))
      .omitted declaration)) .nil)

private def lifetimeBinder : ForeignLifetime := ⟨⟨26, 27⟩, ⟨27, 29⟩, "λ"⟩
private def lifetimeBound : ForeignLifetime := ⟨⟨31, 32⟩, ⟨32, 38⟩, "static"⟩
private def lifetimeSubject : ForeignLifetime := ⟨⟨51, 52⟩, ⟨52, 54⟩, "λ"⟩
private def lifetimePredicateBound : ForeignLifetime := ⟨⟨56, 57⟩, ⟨57, 63⟩, "static"⟩

private def lifetimeHeader : ForeignFnHeader where
  keywordSpan := ⟨16, 18⟩
  name := ⟨⟨19, 20⟩, "f", false⟩
  openParen := ⟨42, 43⟩
  closeParen := ⟨43, 44⟩
  params := []
  returnType := none
  lifetimeParams := some ⟨⟨20, 21⟩,
    [⟨⟨[parameterAttr 21 "a"], lifetimeBinder, some ⟨⟨29, 30⟩, [⟨lifetimeBound, some ⟨39, 40⟩⟩]⟩⟩,
      some ⟨40, 41⟩⟩], ⟨41, 42⟩⟩
  lifetimeWhere := some ⟨⟨45, 50⟩,
    [⟨.lifetime ⟨lifetimeSubject, ⟨⟨54, 55⟩, [⟨lifetimePredicateBound, none⟩]⟩⟩, some ⟨63, 64⟩⟩]⟩

private def lifetimeLeaves (name : ForeignLifetime) : List TokenTree :=
  [.leaf name.apostropheSpan (.punct '\'' .joint), .leaf name.nameSpan (.word name.spelling)]

private def lifetimeMember : List TokenTree :=
  [.leaf ⟨16, 18⟩ (.word "fn"), .leaf ⟨19, 20⟩ (.word "f"),
    .leaf ⟨20, 21⟩ (.punct '<' .joint), .leaf ⟨21, 22⟩ (.punct '#' .alone),
    .group .bracket ⟨22, 23⟩ ⟨24, 25⟩ [.leaf ⟨23, 24⟩ (.word "a")]] ++
  lifetimeLeaves lifetimeBinder ++ [.leaf ⟨29, 30⟩ (.punct ':' .alone)] ++
  lifetimeLeaves lifetimeBound ++
  [.leaf ⟨39, 40⟩ (.punct '+' .joint), .leaf ⟨40, 41⟩ (.punct ',' .joint),
    .leaf ⟨41, 42⟩ (.punct '>' .alone), .group .paren ⟨42, 43⟩ ⟨43, 44⟩ [],
    .leaf ⟨45, 50⟩ (.word "where")] ++
  lifetimeLeaves lifetimeSubject ++ [.leaf ⟨54, 55⟩ (.punct ':' .alone)] ++
  lifetimeLeaves lifetimePredicateBound ++
  [.leaf ⟨63, 64⟩ (.punct ',' .joint), .leaf ⟨64, 65⟩ (.punct ';' .alone)]

example (eof : Nat) (siblings : List TokenTree) :
    parseExternBlockPrefix eof
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨66, 67⟩ lifetimeMember :: siblings) =
      .ok (⟨⟨0, 67⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨66, 67⟩,
        [.declaration ⟨⟨16, 65⟩, [], none, .function lifetimeHeader, ⟨64, 65⟩, none⟩], []⟩, siblings) := by
  have declaration : ForeignDeclarationPrefix productionForeignMemberGrammar true 66 lifetimeMember
      (.function lifetimeHeader) ⟨64, 65⟩ [] := by
    refine .function (spacing := .alone) (afterName := lifetimeMember.drop 2)
      (afterGroup := lifetimeMember.drop 14)
      (by cbv) ?_ .nil (Or.inl rfl) (.omitted (by intro _ _ _ h; cases h)) ?_
    · exact .written (.separated rfl (.bounded (by cbv) (.lifetime (by decide))
        (.bounds (.separated rfl (.lifetime (by decide)) (.stop rfl)))) (.stop rfl))
    · exact .written (.separated rfl
        (.lifetime (.predicate (.lifetime (by decide)) (.bounds (.last rfl (.lifetime (by decide)) rfl rfl))))
        (.stop rfl))
  apply parseExternBlockPrefix_complete
  exact .block .omitted supportsForeignVariadicAbi_iff
    (.stop (by rintro ⟨_, _, _, _, _, h⟩; cases h))
    (.cons (.declaration (.item (qualifier := []) (by cbv)
      (.omitted (by simp [lifetimeMember])) .omitted declaration)) .nil)

#guard match blockPrefix "unsafe extern { fn f<#[a] 'λ: 'static +,>() where 'λ: 'static,; } tail" with
  | .ok (block, [.leaf span (.word "tail")]) =>
    span == ⟨68, 72⟩ && block.closeBrace == ⟨66, 67⟩ &&
    match block.items with
    | [⟨_, [], none, .function header, semi, none⟩] =>
      semi == ⟨64, 65⟩ && header.lifetimeParams.isSome && header.lifetimeWhere.isSome
    | _ => false
  | _ => false

#guard match blockPrefix "unsafe extern { fn f</// é\n 'a:>() where 'a:; fn g() where 'static: 'static; }" with
  | .ok (block, []) =>
    match block.items with
    | [⟨_, _, _, .function f, _, _⟩, ⟨_, _, _, .function g, _, _⟩] =>
      g.lifetimeParams.isNone && g.lifetimeWhere.isSome &&
      match f.lifetimeParams, f.lifetimeWhere with
      | some ⟨_, [⟨⟨[doc], name, some bounds⟩, none⟩], _⟩,
        some ⟨_, [⟨.lifetime ⟨_, predicateBounds⟩, none⟩]⟩ =>
        doc.path.head.spelling == "doc" && doc.span == ⟨21, 27⟩ && name.spelling == "a" &&
        bounds.bounds.isEmpty && predicateBounds.bounds.isEmpty
      | _, _ => false
    | _ => false
  | _ => false

#guard ["fn f<'static>();", "fn f<'r#static>();", "fn f<'_>();", "fn f<'a>() where '_: 'a;",
  "fn f<'a: '_>();", "fn f<'a 'b>();", "fn f<,'a>();", "fn f<'a();", "fn f<'a::'static>();",
  "fn f<'a: 'static ++>();", "fn f<'a>() where , 'a: 'static;", "fn f<'a>() where 'a: +;",
  "fn f<'a>() where 'a;", "fn f<'a>() where 'a: 'static, 'a: 'static", "fn f<'a>() {}",
  "fn f<'a #[a]>();", "fn f<#[a]>();", "fn f<#![a] 'a>();", "fn f<'a: #[a] 'static>();",
  "fn f<'a>() where #[a] 'a: 'static;", "fn f<'a, T>();", "fn f<'a, const N: usize>();",
  "fn f() where for<T> u8: Copy;", "fn f() where u8: core::marker::Copy;",
  "fn f() where u8: Trait<u8>;", "fn f() where u8: 'static;", "fn f() where u8: ;",
  "fn f() where u8 Copy;", "fn f() where (u8)::Copy;", "fn f() where #[a] u8: Copy;",
  "fn f() where u8: Copy -> u8;", "fn f where u8: Copy ();", "static X: u8 where u8: Copy;",
  "fn f() where u8: Copy {}", "fn f() where u8: Copy", "fn f() where u8: Copy,,;",
  "fn f<T>() where u8: Copy;", "fn f<const N: usize>() where u8: Copy;",
  "fn f() where for<const N: usize> u8: Copy;", "fn f() where for<'a, 'b> &'a u8: Copy;",
  "fn f() where for<'a,> &'a u8: Copy;", "fn f() where for<'a: 'static> &'a u8: Copy;",
  "fn f() where for<#[a] 'a> &'a u8: Copy;", "fn f() where for<'_> u8: Copy;",
  "fn f() where for<'static> u8: Copy;", "fn f() where r#for<'a> &'a u8: Copy;",
  "fn f() where for<'a> &'a u8: core::marker::Copy;", "fn f() where for<'a> &'a u8: Copy + Send;",
  "fn f() where for<'a> &'a u8: 'a;", "fn f() where for<'a> &'a u8: ;",
  "fn f() where for<'a> &'a u8 Copy;", "fn f() where for<'a> &'a u8::Copy;",
  "fn f() where for<'a> &'a u8: Copy {}", "fn f() where for<'a> &'a u8: Copy",
  "fn f() where for<'a> &'a u8: Copy -> u8;", "static X: u8 where for<'a> &'a u8: Copy;",
  "fn f()<'a>;", "fn f<'a> where 'a: 'static ();", "static X<'a>: u8;"].all fun member =>
    isParseError ("unsafe extern { " ++ member ++ " } tail")

#guard failsAt "unsafe extern { fn f<'a>() where 'a: } tail" .expected ⟨37, 37⟩

#guard match blockPrefix "unsafe extern { fn f<#[cfg(any())] 'a, 'r#a: 'r#static>() where 'unknown: 'a; }" with
  | .ok (block, []) =>
    match block.items with
    | [⟨_, _, _, .function header, _, _⟩] =>
      match header.lifetimeParams, header.lifetimeWhere with
      | some ⟨_, [⟨⟨[cfg], first, none⟩, _⟩, ⟨⟨[], second, some bounds⟩, _⟩], _⟩,
        some ⟨_, [⟨.lifetime predicate, _⟩]⟩ =>
        cfg.path.head.spelling == "cfg" && first.spelling == "a" && second.spelling == "r#a" &&
        bounds.bounds.map (·.value.spelling) == ["r#static"] && predicate.name.spelling == "unknown"
      | _, _ => false
    | _ => false
  | _ => false

private def mixedWhereTrees : List TokenTree :=
  [.leaf ⟨0, 5⟩ (.word "where"), .leaf ⟨6, 7⟩ (.punct '\'' .joint),
    .leaf ⟨7, 13⟩ (.word "static"), .leaf ⟨13, 14⟩ (.punct ':' .joint),
    .leaf ⟨14, 15⟩ (.punct ',' .alone), .leaf ⟨16, 19⟩ (.word "for"),
    .leaf ⟨19, 20⟩ (.punct '<' .joint), .leaf ⟨20, 21⟩ (.punct '\'' .joint),
    .leaf ⟨21, 23⟩ (.word "λ"), .leaf ⟨23, 24⟩ (.punct '>' .alone),
    .leaf ⟨25, 26⟩ (.punct '&' .joint), .leaf ⟨26, 27⟩ (.punct '\'' .joint),
    .leaf ⟨27, 29⟩ (.word "λ"), .leaf ⟨30, 32⟩ (.word "u8"),
    .leaf ⟨32, 33⟩ (.punct ':' .alone), .leaf ⟨34, 38⟩ (.word "Copy"),
    .leaf ⟨38, 39⟩ (.punct ',' .alone), .leaf ⟨40, 45⟩ (.word "r#Sub"),
    .leaf ⟨45, 46⟩ (.punct ':' .alone), .leaf ⟨47, 54⟩ (.word "r#Trait"),
    .leaf ⟨54, 55⟩ (.punct ',' .joint)]

private def mixedWhereAst : ForeignLifetimeWhere :=
  ⟨⟨0, 5⟩, [⟨.lifetime ⟨⟨⟨6, 7⟩, ⟨7, 13⟩, "static"⟩, ⟨⟨13, 14⟩, []⟩⟩, some ⟨14, 15⟩⟩,
    ⟨.ranked ⟨⟨.ref ⟨25, 32⟩ (some ⟨⟨26, 29⟩, "λ"⟩) .immutable
        (.path ⟨30, 32⟩ ⟨⟨30, 32⟩, "u8", false⟩ []), ⟨32, 33⟩, ⟨⟨34, 38⟩, "Copy", false⟩⟩,
      ⟨16, 19⟩, ⟨19, 20⟩, ⟨⟨20, 21⟩, ⟨21, 23⟩, "λ"⟩, ⟨23, 24⟩⟩, some ⟨38, 39⟩⟩,
    ⟨.unranked ⟨.path ⟨40, 45⟩ ⟨⟨40, 45⟩, "Sub", true⟩ [], ⟨45, 46⟩,
      ⟨⟨47, 54⟩, "Trait", true⟩⟩, some ⟨54, 55⟩⟩]⟩

example (eof : Nat) (siblings : List TokenTree) :
    let suffix := .leaf ⟨55, 56⟩ (.punct ';' .alone) :: siblings
    parseForeignWherePrefix eof (Parser.typePrefix eof) (Parser.identPrefix eof)
      (mixedWhereTrees ++ suffix) = .ok (some mixedWhereAst, suffix) := by
  apply parseForeignWherePrefix_iff.mpr
  exact .written (.separated rfl
    (.lifetime (.predicate (.lifetime (by decide)) (.bounds (.stop rfl))))
    (.separated rfl (.ranked (.lifetime (by decide)) (.predicate (by cbv) (by cbv)))
      (.separated rfl (.unranked rfl (.predicate (by cbv) (by cbv))) (.stop rfl))))

#guard match blockPrefix
    "unsafe extern { fn f() where 'static:, for<'λ> &'λ u8: Copy, r#Sub: r#Trait,; fn g(); } tail" with
  | .ok (block, [.leaf _ (.word "tail")]) =>
    match block.items with
    | [⟨_, _, _, .function f, _, _⟩, ⟨_, _, _, .function g, _, _⟩] =>
      g.name.text == "g" && match f.lifetimeWhere with
      | some ⟨_, [⟨.lifetime _, some _⟩, ⟨.ranked p, some _⟩, ⟨.unranked q, some _⟩]⟩ =>
        p.binder.spelling == "λ" && p.bound.text == "Copy" && q.bound.raw && q.bound.text == "Trait"
      | _ => false
    | _ => false
  | _ => false

/-- info: 'Silmaril.Languages.Rust.Grammar.parseForeignLifetimeParamsPrefix_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseForeignLifetimeParamsPrefix_iff

/-- info: 'Silmaril.Languages.Rust.Grammar.parseForeignTypePredicatePrefix_iff' depends on axioms:
    [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms parseForeignTypePredicatePrefix_iff

/-- info: 'Silmaril.Languages.Rust.Grammar.parseForeignWherePrefix_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseForeignWherePrefix_iff

/-- info: 'Silmaril.Languages.Rust.Grammar.parseExternBlockPrefix_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseExternBlockPrefix_sound

/-- info: 'Silmaril.Languages.Rust.Grammar.parseExternBlockPrefix_complete' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseExternBlockPrefix_complete

end Silmaril.Languages.Rust.Grammar
