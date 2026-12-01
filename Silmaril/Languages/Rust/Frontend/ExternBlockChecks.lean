module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
meta import Silmaril.Languages.Rust.Frontend.Items
meta import Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Rust 2024 extern blocks through the shared item frontend -/

namespace Silmaril.Languages.Rust.Frontend

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨⟨bracket + 1, bracket + 2⟩, none, ⟨⟨bracket + 1, bracket + 2⟩, spelling⟩, []⟩, .bare⟩

private def docAttr (span : Span) (spelling : String) (style : AttributeStyle := .outer) : Attribute :=
  ⟨span, span, style, span, span, none, ⟨span, none, ⟨span, "doc"⟩, []⟩,
    .equals span [.leaf span (.literal .string spelling)]⟩

private def typeAt (span : Span) (name : String) : Ty := .path span ⟨span, name, false⟩ []

private def fileSource :=
  "#![a]\n/// é\n#[b]\nunsafe extern r#\"C\"# {\n/// f\n#[c]\nsafe fn r#safe(x: u8) -> u8;\n" ++
  "unsafe static mut X: u8;\nstatic safe: u8;\nfn f();\n}\nstruct S; \n"

private def decoratedBlock : Decorated Item :=
  ⟨⟨[docAttr ⟨6, 12⟩ "\" é\"", bareAttr 13 "b"], none⟩,
    .externBlock ⟨⟨18, 132⟩, ⟨18, 24⟩, ⟨25, 31⟩, some ⟨⟨32, 38⟩, "r#\"C\"#"⟩, ⟨39, 40⟩, ⟨131, 132⟩,
      [.declaration ⟨⟨52, 80⟩, [docAttr ⟨41, 46⟩ "\" f\"", bareAttr 47 "c"], some (.safe ⟨52, 56⟩),
        .function ⟨⟨57, 59⟩, ⟨⟨60, 66⟩, "safe", true⟩, ⟨66, 67⟩, ⟨72, 73⟩,
          [⟨⟨67, 72⟩, .named ⟨⟨67, 68⟩, "x", false⟩, ⟨68, 69⟩, typeAt ⟨70, 72⟩ "u8", none, []⟩],
          some (⟨74, 76⟩, typeAt ⟨77, 79⟩ "u8"), none, none, none⟩, ⟨79, 80⟩, none⟩,
       .declaration ⟨⟨81, 105⟩, [], some (.«unsafe» ⟨81, 87⟩),
        .static ⟨88, 94⟩ (some ⟨95, 98⟩) ⟨⟨99, 100⟩, "X", false⟩ ⟨100, 101⟩
          (typeAt ⟨102, 104⟩ "u8"), ⟨104, 105⟩, none⟩,
       .declaration ⟨⟨106, 122⟩, [], none,
        .static ⟨106, 112⟩ none ⟨⟨113, 117⟩, "safe", false⟩ ⟨117, 118⟩
          (typeAt ⟨119, 121⟩ "u8"), ⟨121, 122⟩, none⟩,
       .declaration ⟨⟨123, 130⟩, [], none,
        .function ⟨⟨123, 125⟩, ⟨⟨126, 127⟩, "f", false⟩, ⟨127, 128⟩, ⟨128, 129⟩, [], none, none, none, none⟩,
        ⟨129, 130⟩, none⟩], []⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile fileSource = .ok ⟨⟨0, 144⟩, [bareAttr 0 "a" true],
    [decoratedBlock, ⟨⟨[], none⟩,
      .structItem ⟨⟨133, 142⟩, ⟨133, 139⟩, ⟨⟨140, 141⟩, "S", false⟩, .unit ⟨141, 142⟩⟩⟩]⟩ := by cbv

example : decoratedBlock.value.span = ⟨18, 132⟩ := rfl

example : parseItemFile "unsafe extern \"C\" { #[a] pub safe fn f(#[b] _: u8); } struct Tail;" =
  .ok ⟨⟨0, 66⟩, [],
    [⟨⟨[], none⟩, .externBlock ⟨⟨0, 53⟩, ⟨0, 6⟩, ⟨7, 13⟩, some ⟨⟨14, 17⟩, "\"C\""⟩, ⟨18, 19⟩, ⟨52, 53⟩,
      [.declaration ⟨⟨29, 51⟩, [bareAttr 20 "a"], some (.safe ⟨29, 33⟩),
        .function ⟨⟨34, 36⟩, ⟨⟨37, 38⟩, "f", false⟩, ⟨38, 39⟩, ⟨49, 50⟩,
          [⟨⟨44, 49⟩, .wildcard ⟨44, 45⟩, ⟨45, 46⟩, typeAt ⟨47, 49⟩ "u8", none, [bareAttr 39 "b"]⟩],
          none, none, none, none⟩, ⟨50, 51⟩, some (.pub ⟨25, 28⟩)⟩], []⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨54, 66⟩, ⟨54, 60⟩, ⟨⟨61, 65⟩, "Tail", false⟩, .unit ⟨65, 66⟩⟩⟩]⟩ := by cbv

#guard match parseItemFile ("mod m { unsafe extern r#\"C\"# { pub(in crate::m) unsafe fn f(#[a] r#mut: ...,); } " ++
    "struct Tail; } struct End;") with
  | .ok ⟨_, _, [⟨_, .modItem m⟩, ⟨_, .structItem ending⟩]⟩ =>
    match m.body with
    | .inline _ _ _ [⟨_, .externBlock block⟩, ⟨_, .structItem following⟩] =>
      match block.members with
      | [.declaration ⟨_, [], some (.«unsafe» qualifier), .function header, semi,
          some (.restrictedIn pubSpan _ _ restriction close)⟩] =>
        qualifier == ⟨48, 54⟩ && semi == ⟨77, 78⟩ && pubSpan == ⟨31, 34⟩ &&
        restriction.span == ⟨38, 46⟩ && close == ⟨46, 47⟩ && header.params.isEmpty &&
        following.span == ⟨81, 93⟩ && ending.span == ⟨96, 107⟩ &&
        (match header.variadic with
          | some marker =>
            marker.span == ⟨65, 75⟩ && marker.commaSpan == some ⟨75, 76⟩ &&
            (match marker.binder, marker.outerAttrs with
              | some ⟨.named name, colon⟩, [attr] =>
                name.text == "mut" && name.raw && name.span == ⟨65, 70⟩ && colon == ⟨70, 71⟩ &&
                attr.path.head.spelling == "a" && attr.span == ⟨60, 64⟩
              | _, _ => false)
          | none => false)
      | _ => false
    | _ => false
  | _ => false

#guard match parseItemFile "unsafe extern { fn f(#[cfg(any())] x: Missing, /// é\n _: u8); }" with
  | .ok ⟨_, _, [⟨_, .externBlock block⟩]⟩ =>
    match block.members with
    | [.declaration ⟨_, _, _, .function header, _, _⟩] =>
      match header.params with
      | [⟨_, .named name, _, .path _ ty [], _, [cfg]⟩, ⟨_, .wildcard _, _, _, _, [doc]⟩] =>
        name.text == "x" && ty.text == "Missing" && cfg.path.head.spelling == "cfg" &&
        doc.path.head.spelling == "doc" && doc.span == ⟨47, 53⟩
      | _ => false
    | _ => false
  | _ => false

example : parseItemFile "unsafe extern { crate::emit!(fn f();); static X: u8; } struct Tail;" =
  .ok ⟨⟨0, 67⟩, [],
    [⟨⟨[], none⟩, .externBlock ⟨⟨0, 54⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨53, 54⟩,
       [.macroInvocation ⟨[],
          ⟨⟨16, 37⟩, ⟨⟨16, 27⟩, none, ⟨⟨16, 21⟩, "crate"⟩, [⟨⟨21, 23⟩, ⟨⟨23, 27⟩, "emit"⟩⟩]⟩,
            ⟨27, 28⟩, ⟨.paren, ⟨28, 29⟩, ⟨36, 37⟩,
              [.leaf ⟨29, 31⟩ (.word "fn"), .leaf ⟨32, 33⟩ (.word "f"),
               .group .paren ⟨33, 34⟩ ⟨34, 35⟩ [], .leaf ⟨35, 36⟩ (.punct ';' .alone)]⟩⟩, some ⟨37, 38⟩⟩,
        .declaration ⟨⟨39, 52⟩, [], none, .static ⟨39, 45⟩ none ⟨⟨46, 47⟩, "X", false⟩ ⟨47, 48⟩
          (typeAt ⟨49, 51⟩ "u8"), ⟨51, 52⟩, none⟩], []⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨55, 67⟩, ⟨55, 61⟩, ⟨⟨62, 66⟩, "Tail", false⟩, .unit ⟨66, 67⟩⟩⟩]⟩ := by cbv

example : parseItemFile
    "mod m { unsafe extern { /// é\n safe!{} pub(crate) safe fn f(); } struct Tail; } struct End;" =
  .ok ⟨⟨0, 92⟩, [],
    [⟨⟨[], none⟩, .modItem ⟨⟨0, 80⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩, .inline ⟨6, 7⟩ ⟨79, 80⟩ []
       [⟨⟨[], none⟩, .externBlock ⟨⟨8, 65⟩, ⟨8, 14⟩, ⟨15, 21⟩, none, ⟨22, 23⟩, ⟨64, 65⟩,
          [.macroInvocation ⟨[docAttr ⟨24, 30⟩ "\" é\""],
             ⟨⟨32, 39⟩, ⟨⟨32, 36⟩, none, ⟨⟨32, 36⟩, "safe"⟩, []⟩, ⟨36, 37⟩, ⟨.brace, ⟨37, 38⟩, ⟨38, 39⟩, []⟩⟩,
             none⟩,
           .declaration ⟨⟨51, 63⟩, [], some (.safe ⟨51, 55⟩),
             .function ⟨⟨56, 58⟩, ⟨⟨59, 60⟩, "f", false⟩, ⟨60, 61⟩, ⟨61, 62⟩, [], none, none, none, none⟩,
             ⟨62, 63⟩, some (.restricted ⟨40, 43⟩ ⟨43, 44⟩ .crate ⟨44, 49⟩ ⟨49, 50⟩)⟩], []⟩⟩,
        ⟨⟨[], none⟩, .structItem ⟨⟨66, 78⟩, ⟨66, 72⟩, ⟨⟨73, 77⟩, "Tail", false⟩, .unit ⟨77, 78⟩⟩⟩]⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨81, 92⟩, ⟨81, 87⟩, ⟨⟨88, 91⟩, "End", false⟩, .unit ⟨91, 92⟩⟩⟩]⟩ := by cbv

#guard match parseItemFile "unsafe extern { #[cfg(any())] missing!(); fn f(); empty!{} }" with
  | .ok ⟨_, _, [⟨_, .externBlock block⟩]⟩ =>
    match block.members, block.items with
    | [.macroInvocation m, .declaration _, .macroInvocation _], [f] =>
      (m.outerAttrs.any fun attr => attr.path.head.spelling == "cfg") &&
        m.invocation.path.head.spelling == "missing" && f.span == ⟨42, 49⟩ &&
        block.members.map ForeignMember.span == [⟨30, 41⟩, ⟨42, 49⟩, ⟨50, 58⟩]
    | _, _ => false
  | _ => false

example : parseItemFile "unsafe extern { //! é\n #![cfg(any())] fn f(); } struct Tail;" =
  .ok ⟨⟨0, 61⟩, [],
    [⟨⟨[], none⟩, .externBlock ⟨⟨0, 48⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨47, 48⟩,
      [.declaration ⟨⟨39, 46⟩, [], none,
        .function ⟨⟨39, 41⟩, ⟨⟨42, 43⟩, "f", false⟩, ⟨43, 44⟩, ⟨44, 45⟩, [], none, none, none, none⟩,
        ⟨45, 46⟩, none⟩],
      [docAttr ⟨16, 22⟩ "\" é\"" (.inner ⟨16, 22⟩),
       ⟨⟨24, 38⟩, ⟨24, 25⟩, .inner ⟨25, 26⟩, ⟨26, 27⟩, ⟨37, 38⟩, none,
         ⟨⟨27, 30⟩, none, ⟨⟨27, 30⟩, "cfg"⟩, []⟩,
         .delimited .paren ⟨30, 31⟩ ⟨36, 37⟩
           [.leaf ⟨31, 34⟩ (.word "any"), .group .paren ⟨34, 35⟩ ⟨35, 36⟩ []]⟩]⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨49, 61⟩, ⟨49, 55⟩, ⟨⟨56, 60⟩, "Tail", false⟩, .unit ⟨60, 61⟩⟩⟩]⟩ := by cbv

example : parseItemFile ("mod m { #![a] unsafe extern \"C\" { /*! β */ #![b] /// item\n" ++
    " pub(in crate::m) unsafe static mut X: u8; } struct Tail; } struct End;") =
  .ok ⟨⟨0, 130⟩, [],
    [⟨⟨[], none⟩, .modItem ⟨⟨0, 118⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩,
      .inline ⟨6, 7⟩ ⟨117, 118⟩ [bareAttr 8 "a" true]
        [⟨⟨[], none⟩, .externBlock ⟨⟨14, 103⟩, ⟨14, 20⟩, ⟨21, 27⟩, some ⟨⟨28, 31⟩, "\"C\""⟩,
           ⟨32, 33⟩, ⟨102, 103⟩,
           [.declaration ⟨⟨77, 101⟩, [docAttr ⟨50, 58⟩ "\" item\""], some (.«unsafe» ⟨77, 83⟩),
             .static ⟨84, 90⟩ (some ⟨91, 94⟩) ⟨⟨95, 96⟩, "X", false⟩ ⟨96, 97⟩
               (typeAt ⟨98, 100⟩ "u8"), ⟨100, 101⟩,
             some (.restrictedIn ⟨60, 63⟩ ⟨63, 64⟩ ⟨64, 66⟩
               ⟨⟨67, 75⟩, none, ⟨⟨67, 72⟩, "crate"⟩, [⟨⟨72, 74⟩, ⟨⟨74, 75⟩, "m"⟩⟩]⟩ ⟨75, 76⟩)⟩],
           [docAttr ⟨34, 43⟩ "\" β \"" (.inner ⟨34, 43⟩), bareAttr 44 "b" true]⟩⟩,
         ⟨⟨[], none⟩, .structItem ⟨⟨104, 116⟩, ⟨104, 110⟩, ⟨⟨111, 115⟩, "Tail", false⟩,
           .unit ⟨115, 116⟩⟩⟩]⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨119, 130⟩, ⟨119, 125⟩, ⟨⟨126, 129⟩, "End", false⟩,
       .unit ⟨129, 130⟩⟩⟩]⟩ := by cbv

#guard match parseItemFile ("/*é*/ unsafe extern \"\\x43\" { fn f(...); } " ++
    "mod m { unsafe extern \"c\\u{64}ecl-unwind\" { fn g(_: ...); } struct Tail; }") with
  | .ok ⟨_, _, [⟨_, .externBlock outerBlock⟩,
      ⟨_, .modItem ⟨_, _, _, .inline _ _ _ [⟨_, .externBlock innerBlock⟩, ⟨_, .structItem tail⟩]⟩⟩]⟩ =>
    match outerBlock.abi, innerBlock.abi, outerBlock.items, innerBlock.items with
    | some outerAbi, some innerAbi, [⟨_, _, _, .function f, _, _⟩], [⟨_, _, _, .function g, _, _⟩] =>
      outerAbi.spelling == "\"\\x43\"" && outerAbi.span == ⟨21, 27⟩ &&
      innerAbi.spelling == "\"c\\u{64}ecl-unwind\"" && innerAbi.span == ⟨65, 84⟩ &&
      f.variadic.isSome && g.variadic.isSome && tail.span == ⟨103, 115⟩
    | _, _, _, _ => false
  | _ => false

example : parseItemFile "unsafe extern { #[a] pub safe fn f(_: i32, ...); } struct Tail;" =
  .ok ⟨⟨0, 63⟩, [],
    [⟨⟨[], none⟩, .externBlock ⟨⟨0, 50⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨49, 50⟩,
      [.declaration ⟨⟨25, 48⟩, [bareAttr 16 "a"], some (.safe ⟨25, 29⟩),
        .function ⟨⟨30, 32⟩, ⟨⟨33, 34⟩, "f", false⟩, ⟨34, 35⟩, ⟨46, 47⟩,
          [⟨⟨35, 41⟩, .wildcard ⟨35, 36⟩, ⟨36, 37⟩, typeAt ⟨38, 41⟩ "i32", some ⟨41, 42⟩, []⟩],
          none, some ⟨⟨43, 44⟩, ⟨44, 45⟩, ⟨45, 46⟩, none, none, []⟩, none, none⟩,
        ⟨47, 48⟩, some (.pub ⟨21, 24⟩)⟩], []⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨51, 63⟩, ⟨51, 57⟩, ⟨⟨58, 62⟩, "Tail", false⟩, .unit ⟨62, 63⟩⟩⟩]⟩ := by cbv

set_option maxRecDepth 4096 in
example : parseItemFile
    "mod m { unsafe extern \"C-unwind\" { /// v\n pub(in crate::m) unsafe fn f(x: i32, ...,); } struct Tail; }" =
  .ok ⟨⟨0, 102⟩, [],
    [⟨⟨[], none⟩, .modItem ⟨⟨0, 102⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩, .inline ⟨6, 7⟩ ⟨101, 102⟩ []
      [⟨⟨[], none⟩, .externBlock
        ⟨⟨8, 87⟩, ⟨8, 14⟩, ⟨15, 21⟩, some ⟨⟨22, 32⟩, "\"C-unwind\""⟩, ⟨33, 34⟩, ⟨86, 87⟩,
          [.declaration ⟨⟨59, 85⟩, [docAttr ⟨35, 40⟩ "\" v\""], some (.«unsafe» ⟨59, 65⟩),
            .function ⟨⟨66, 68⟩, ⟨⟨69, 70⟩, "f", false⟩, ⟨70, 71⟩, ⟨83, 84⟩,
              [⟨⟨71, 77⟩, .named ⟨⟨71, 72⟩, "x", false⟩, ⟨72, 73⟩, typeAt ⟨74, 77⟩ "i32", some ⟨77, 78⟩, []⟩],
              none, some ⟨⟨79, 80⟩, ⟨80, 81⟩, ⟨81, 82⟩, some ⟨82, 83⟩, none, []⟩, none, none⟩,
            ⟨84, 85⟩, some (.restrictedIn ⟨42, 45⟩ ⟨45, 46⟩ ⟨46, 48⟩
              ⟨⟨49, 57⟩, none, ⟨⟨49, 54⟩, "crate"⟩, [⟨⟨54, 56⟩, ⟨⟨56, 57⟩, "m"⟩⟩]⟩ ⟨57, 58⟩)⟩], []⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨88, 100⟩, ⟨88, 94⟩, ⟨⟨95, 99⟩, "Tail", false⟩, .unit ⟨99, 100⟩⟩⟩]⟩⟩]⟩ := by cbv

set_option maxRecDepth 4096 in
example : parseItemFile "unsafe extern { #[a] pub safe fn f(é: ...); } struct Tail;" =
  .ok ⟨⟨0, 59⟩, [],
    [⟨⟨[], none⟩, .externBlock ⟨⟨0, 46⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨45, 46⟩,
      [.declaration ⟨⟨25, 44⟩, [bareAttr 16 "a"], some (.safe ⟨25, 29⟩),
        .function ⟨⟨30, 32⟩, ⟨⟨33, 34⟩, "f", false⟩, ⟨34, 35⟩, ⟨42, 43⟩,
          [], none, some ⟨⟨39, 40⟩, ⟨40, 41⟩, ⟨41, 42⟩, none,
            some ⟨.named ⟨⟨35, 37⟩, "é", false⟩, ⟨37, 38⟩⟩, []⟩, none, none⟩, ⟨43, 44⟩, some (.pub ⟨21, 24⟩)⟩], []⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨47, 59⟩, ⟨47, 53⟩, ⟨⟨54, 58⟩, "Tail", false⟩, .unit ⟨58, 59⟩⟩⟩]⟩ := by cbv

#guard match parseItemFile "unsafe extern { fn f(...); } mod m { unsafe extern { fn g(...,); } }" with
  | .ok ⟨_, _, [⟨_, .externBlock outerBlock⟩,
      ⟨_, .modItem ⟨_, _, _, .inline _ _ _ [⟨_, .externBlock innerBlock⟩]⟩⟩]⟩ =>
    match outerBlock.items, innerBlock.items with
    | [⟨_, _, _, .function f, _, _⟩], [⟨_, _, _, .function g, _, _⟩] =>
      f.params.isEmpty && g.params.isEmpty &&
        (f.variadic.any fun marker => marker.binder.isNone && marker.commaSpan.isNone) &&
        (g.variadic.any fun marker => marker.binder.isNone && marker.commaSpan.isSome)
    | _, _ => false
  | _ => false

set_option maxRecDepth 4096 in
example : parseItemFile
    "mod m { unsafe extern \"C-unwind\" { /// v\n pub(in crate::m) unsafe fn f(_: i32, _: ...,); } struct Tail; }" =
  .ok ⟨⟨0, 105⟩, [],
    [⟨⟨[], none⟩, .modItem ⟨⟨0, 105⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩, .inline ⟨6, 7⟩ ⟨104, 105⟩ []
      [⟨⟨[], none⟩, .externBlock
        ⟨⟨8, 90⟩, ⟨8, 14⟩, ⟨15, 21⟩, some ⟨⟨22, 32⟩, "\"C-unwind\""⟩, ⟨33, 34⟩, ⟨89, 90⟩,
          [.declaration ⟨⟨59, 88⟩, [docAttr ⟨35, 40⟩ "\" v\""], some (.«unsafe» ⟨59, 65⟩),
            .function ⟨⟨66, 68⟩, ⟨⟨69, 70⟩, "f", false⟩, ⟨70, 71⟩, ⟨86, 87⟩,
              [⟨⟨71, 77⟩, .wildcard ⟨71, 72⟩, ⟨72, 73⟩, typeAt ⟨74, 77⟩ "i32", some ⟨77, 78⟩, []⟩],
              none, some ⟨⟨82, 83⟩, ⟨83, 84⟩, ⟨84, 85⟩, some ⟨85, 86⟩,
                some ⟨.wildcard ⟨79, 80⟩, ⟨80, 81⟩⟩, []⟩, none, none⟩,
            ⟨87, 88⟩, some (.restrictedIn ⟨42, 45⟩ ⟨45, 46⟩ ⟨46, 48⟩
              ⟨⟨49, 57⟩, none, ⟨⟨49, 54⟩, "crate"⟩, [⟨⟨54, 56⟩, ⟨⟨56, 57⟩, "m"⟩⟩]⟩ ⟨57, 58⟩)⟩], []⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨91, 103⟩, ⟨91, 97⟩, ⟨⟨98, 102⟩, "Tail", false⟩, .unit ⟨102, 103⟩⟩⟩]⟩⟩]⟩ := by cbv

example : parseItemFile "unsafe extern { #[a] pub safe fn f(_: u8); } struct Tail;" =
  .ok ⟨⟨0, 57⟩, [],
    [⟨⟨[], none⟩, .externBlock ⟨⟨0, 44⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨43, 44⟩,
      [.declaration ⟨⟨25, 42⟩, [bareAttr 16 "a"], some (.safe ⟨25, 29⟩),
        .function ⟨⟨30, 32⟩, ⟨⟨33, 34⟩, "f", false⟩, ⟨34, 35⟩, ⟨40, 41⟩,
          [⟨⟨35, 40⟩, .wildcard ⟨35, 36⟩, ⟨36, 37⟩, typeAt ⟨38, 40⟩ "u8", none, []⟩], none, none, none, none⟩,
        ⟨41, 42⟩, some (.pub ⟨21, 24⟩)⟩], []⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨45, 57⟩, ⟨45, 51⟩, ⟨⟨52, 56⟩, "Tail", false⟩, .unit ⟨56, 57⟩⟩⟩]⟩ := by cbv

set_option maxRecDepth 4096 in
example : parseItemFile
    "mod m { unsafe extern { /// demo\n pub(in crate::m) unsafe fn f(_: u8, é: u16,); } struct Tail; }" =
  .ok ⟨⟨0, 97⟩, [],
    [⟨⟨[], none⟩, .modItem ⟨⟨0, 97⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩,
      .inline ⟨6, 7⟩ ⟨96, 97⟩ []
        [⟨⟨[], none⟩, .externBlock ⟨⟨8, 82⟩, ⟨8, 14⟩, ⟨15, 21⟩, none, ⟨22, 23⟩, ⟨81, 82⟩,
          [.declaration ⟨⟨51, 80⟩, [docAttr ⟨24, 32⟩ "\" demo\""], some (.«unsafe» ⟨51, 57⟩),
            .function ⟨⟨58, 60⟩, ⟨⟨61, 62⟩, "f", false⟩, ⟨62, 63⟩, ⟨78, 79⟩,
              [⟨⟨63, 68⟩, .wildcard ⟨63, 64⟩, ⟨64, 65⟩, typeAt ⟨66, 68⟩ "u8", some ⟨68, 69⟩, []⟩,
               ⟨⟨70, 77⟩, .named ⟨⟨70, 72⟩, "é", false⟩, ⟨72, 73⟩, typeAt ⟨74, 77⟩ "u16", some ⟨77, 78⟩, []⟩], none, none, none, none⟩,
            ⟨79, 80⟩, some (.restrictedIn ⟨34, 37⟩ ⟨37, 38⟩ ⟨38, 40⟩
              ⟨⟨41, 49⟩, none, ⟨⟨41, 46⟩, "crate"⟩, [⟨⟨46, 48⟩, ⟨⟨48, 49⟩, "m"⟩⟩]⟩ ⟨49, 50⟩)⟩], []⟩⟩,
         ⟨⟨[], none⟩, .structItem ⟨⟨83, 95⟩, ⟨83, 89⟩, ⟨⟨90, 94⟩, "Tail", false⟩, .unit ⟨94, 95⟩⟩⟩]⟩⟩]⟩ := by cbv

example : parseItemFile "/*é*/ unsafe extern { #[a] pub safe fn safe(); pub(crate) static S: u8; } struct Tail;" =
    .ok ⟨⟨0, 87⟩, [],
      [⟨⟨[], none⟩, .externBlock ⟨⟨7, 74⟩, ⟨7, 13⟩, ⟨14, 20⟩, none, ⟨21, 22⟩, ⟨73, 74⟩,
        [.declaration ⟨⟨32, 47⟩, [bareAttr 23 "a"], some (.safe ⟨32, 36⟩),
          .function ⟨⟨37, 39⟩, ⟨⟨40, 44⟩, "safe", false⟩, ⟨44, 45⟩, ⟨45, 46⟩, [], none, none, none, none⟩,
          ⟨46, 47⟩, some (.pub ⟨28, 31⟩)⟩,
         .declaration ⟨⟨59, 72⟩, [], none, .static ⟨59, 65⟩ none ⟨⟨66, 67⟩, "S", false⟩ ⟨67, 68⟩
           (typeAt ⟨69, 71⟩ "u8"), ⟨71, 72⟩, some (.restricted ⟨48, 51⟩ ⟨51, 52⟩ .crate ⟨52, 57⟩ ⟨57, 58⟩)⟩], []⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨75, 87⟩, ⟨75, 81⟩, ⟨⟨82, 86⟩, "Tail", false⟩, .unit ⟨86, 87⟩⟩⟩]⟩ := by cbv

set_option maxRecDepth 4096 in
example : parseItemFile ("mod m { unsafe extern { /// x\n #[a] pub(in crate::m) unsafe static mut r#safe: u8; " ++
    "pub(self) fn f(); pub(super) safe static X: u8; } struct Tail; } struct End;") =
  .ok ⟨⟨0, 159⟩, [],
    [⟨⟨[], none⟩, .modItem ⟨⟨0, 147⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩,
      .inline ⟨6, 7⟩ ⟨146, 147⟩ []
        [⟨⟨[], none⟩, .externBlock ⟨⟨8, 132⟩, ⟨8, 14⟩, ⟨15, 21⟩, none, ⟨22, 23⟩, ⟨131, 132⟩,
          [.declaration ⟨⟨53, 82⟩, [docAttr ⟨24, 29⟩ "\" x\"", bareAttr 31 "a"], some (.«unsafe» ⟨53, 59⟩),
            .static ⟨60, 66⟩ (some ⟨67, 70⟩) ⟨⟨71, 77⟩, "safe", true⟩ ⟨77, 78⟩ (typeAt ⟨79, 81⟩ "u8"),
            ⟨81, 82⟩, some (.restrictedIn ⟨36, 39⟩ ⟨39, 40⟩ ⟨40, 42⟩
              ⟨⟨43, 51⟩, none, ⟨⟨43, 48⟩, "crate"⟩, [⟨⟨48, 50⟩, ⟨⟨50, 51⟩, "m"⟩⟩]⟩ ⟨51, 52⟩)⟩,
           .declaration ⟨⟨93, 100⟩, [], none, .function ⟨⟨93, 95⟩, ⟨⟨96, 97⟩, "f", false⟩, ⟨97, 98⟩, ⟨98, 99⟩, [], none, none, none, none⟩,
            ⟨99, 100⟩, some (.restricted ⟨83, 86⟩ ⟨86, 87⟩ .self ⟨87, 91⟩ ⟨91, 92⟩)⟩,
           .declaration ⟨⟨112, 130⟩, [], some (.safe ⟨112, 116⟩),
            .static ⟨117, 123⟩ none ⟨⟨124, 125⟩, "X", false⟩ ⟨125, 126⟩ (typeAt ⟨127, 129⟩ "u8"),
            ⟨129, 130⟩, some (.restricted ⟨101, 104⟩ ⟨104, 105⟩ .super ⟨105, 110⟩ ⟨110, 111⟩)⟩], []⟩⟩,
         ⟨⟨[], none⟩, .structItem ⟨⟨133, 145⟩, ⟨133, 139⟩, ⟨⟨140, 144⟩, "Tail", false⟩, .unit ⟨144, 145⟩⟩⟩]⟩⟩,
     ⟨⟨[], none⟩, .structItem ⟨⟨148, 159⟩, ⟨148, 154⟩, ⟨⟨155, 158⟩, "End", false⟩, .unit ⟨158, 159⟩⟩⟩]⟩ := by cbv

example : parseItemFile "mod m { #![a] #[b] unsafe extern {} enum E<T> { V(T) } }\nunsafe extern \"system\" {}" =
    .ok ⟨⟨0, 82⟩, [],
      [⟨⟨[], none⟩, .modItem ⟨⟨0, 56⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩,
        .inline ⟨6, 7⟩ ⟨55, 56⟩ [bareAttr 8 "a" true]
          [⟨⟨[bareAttr 14 "b"], none⟩, .externBlock ⟨⟨19, 35⟩, ⟨19, 25⟩, ⟨26, 32⟩,
            none, ⟨33, 34⟩, ⟨34, 35⟩, [], []⟩⟩,
           ⟨⟨[], none⟩, .genericEnumItem ⟨⟨36, 54⟩, ⟨36, 40⟩, ⟨⟨41, 42⟩, "E", false⟩,
             some ⟨⟨42, 45⟩, ⟨42, 43⟩, [⟨.type ⟨43, 44⟩ ⟨⟨43, 44⟩, "T", false⟩ none, none⟩], ⟨44, 45⟩⟩,
             none, ⟨46, 47⟩, ⟨53, 54⟩,
             [⟨⟨[], none⟩, ⟨⟨48, 52⟩, ⟨⟨48, 49⟩, "V", false⟩, .tuple ⟨49, 50⟩ ⟨51, 52⟩
               [⟨⟨[], none⟩, ⟨⟨50, 51⟩, typeAt ⟨50, 51⟩ "T", none⟩⟩], none⟩⟩]⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .externBlock ⟨⟨57, 82⟩, ⟨57, 63⟩, ⟨64, 70⟩, some ⟨⟨71, 79⟩, "\"system\""⟩,
         ⟨80, 81⟩, ⟨81, 82⟩, [], []⟩⟩]⟩ := by cbv

example (suffix : List TokenTree) :
    Grammar.parseItemPrefix 40
      (.leaf ⟨0, 1⟩ (.punct '#' .alone) ::
        .group .bracket ⟨1, 2⟩ ⟨3, 4⟩ [.leaf ⟨2, 3⟩ (.word "b")] ::
        .leaf ⟨5, 11⟩ (.word "unsafe") :: .leaf ⟨12, 18⟩ (.word "extern") ::
        .group .brace ⟨19, 20⟩ ⟨20, 21⟩ [] :: suffix) =
      .ok (⟨⟨[bareAttr 0 "b"], none⟩,
        .externBlock ⟨⟨5, 21⟩, ⟨5, 11⟩, ⟨12, 18⟩, none, ⟨19, 20⟩, ⟨20, 21⟩, [], []⟩⟩, suffix) := by cbv

#guard ["\"C\"", "\"\\x43\"", "\"x-未知\"", "r\"C\"", "r##\"C\"##"].all fun spelling =>
  match parseItemFile ("unsafe extern " ++ spelling ++ " {}") with
  | .ok ⟨_, [], [⟨_, .externBlock block⟩]⟩ =>
    block.abi.any fun abi => abi.spelling == spelling && abi.span == ⟨14, 14 + spelling.utf8ByteSize⟩
  | _ => false

#guard match parseItemFile "unsafe extern { unsafe fn safe(); safe static mut r#unsafe: Unknown; }" with
  | .ok ⟨_, [], [⟨_, .externBlock ⟨_, _, _, none, _, _,
      [.declaration ⟨_, [], some (.«unsafe» _), .function header, _, none⟩,
       .declaration ⟨_, [], some (.safe _), .static _ (some _) name _ (.path _ ty []), _, none⟩], []⟩⟩]⟩ =>
    header.name.text == "safe" && !header.name.raw &&
    name.text == "unsafe" && name.raw && ty.text == "Unknown"
  | _ => false

#guard match parseItemFile "fn safe(r#safe: u8) {} fn r#safe() {} safe!{} ::safe::r#safe!{} r#unsafe::r#extern!{}" with
  | .ok ⟨_, [], [⟨_, .fnItem plain⟩, ⟨_, .fnItem raw⟩, ⟨_, .macroItem weak⟩,
      ⟨_, .macroItem rooted⟩, ⟨_, .macroItem rawKeywords⟩]⟩ =>
    plain.name.text == "safe" && !plain.name.raw &&
    (plain.params.head?.any fun p => p.binder.name.text == "safe" && p.binder.name.raw) &&
    raw.name.text == "safe" && raw.name.raw && weak.invocation.path.head.spelling == "safe" &&
    rooted.invocation.path.leadingColonColon.isSome && rooted.invocation.path.head.spelling == "safe" &&
    rooted.invocation.path.tail.map (·.segment.spelling) == ["r#safe"] &&
    rawKeywords.invocation.path.head.spelling == "r#unsafe" &&
    rawKeywords.invocation.path.tail.map (·.segment.spelling) == ["r#extern"]
  | _ => false

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "mod m { unsafe extern { pub(crate) m!{} } struct Tail; }" =
    some (.parse, .unsupported, ⟨24, 34⟩, "visibility is not allowed on foreign macro invocations") := by cbv

example : issue "mod m { unsafe extern { #![a] pub(crate) #![b] fn f(); } struct Tail; }" =
    some (.parse, .expected, ⟨41, 42⟩, "expected a foreign fn or static declaration") := by cbv

example : issue "mod m { unsafe extern { fn f(); /*! β */ } struct Tail; }" =
    some (.parse, .unsupported, ⟨32, 41⟩, "expected an outer attribute") := by cbv

#guard [ ("pub unsafe extern {}", ⟨0, 3⟩), ("pub(crate) unsafe extern {}", ⟨0, 10⟩),
    ("pub(self) unsafe extern {}", ⟨0, 9⟩), ("pub(super) unsafe extern {}", ⟨0, 10⟩),
    ("mod m { #[a] pub(in crate::m) unsafe extern {} }", ⟨13, 29⟩)].all fun (source, span) =>
  issue source == some (.parse, .unsupported, span, "visibility is not allowed on extern blocks")

example : issue "mod m { unsafe extern \"C\" }" =
    some (.parse, .expected, ⟨26, 26⟩, "expected extern block braces") := by cbv
example : issue "unsafe extern { fn f() } struct S;" =
    some (.parse, .expected, ⟨23, 23⟩, "expected ;") := by cbv
example : issue "unsafe extern { static X: u8 = 0; }" =
    some (.parse, .expected, ⟨29, 30⟩, "expected ;") := by cbv
example : issue "unsafe extern { fn f() {} }" =
    some (.parse, .unsupported, ⟨23, 25⟩, "a foreign function declaration must end with a semicolon") := by cbv
example : issue "unsafe extern { pub(crate) } struct Tail;" =
    some (.parse, .expected, ⟨27, 27⟩, "expected a foreign fn or static declaration") := by cbv
example : issue "unsafe extern { pub safe fn f() } struct Tail;" =
    some (.parse, .expected, ⟨32, 32⟩, "expected ;") := by cbv
example : issue "mod m { unsafe extern { pub(crate) unsafe fn f(_: u8, mut r#safe: u8); } }" =
    some (.parse, .unsupported, ⟨54, 64⟩,
      "mutable bindings are not allowed in foreign function parameters") := by cbv
example : issue "unsafe extern { fn f(r#_: u8); }" =
    some (.lex, .invalidLexeme, ⟨21, 24⟩, "invalid raw identifier") := by cbv
example : issue "unsafe extern \"Rust\" { fn f(x: i32, ...); } struct Tail;" =
    some (.parse, .unsupported, ⟨36, 39⟩,
      "variadic parameters require a supported C-family ABI spelling") := by cbv
example : issue "unsafe extern \"Rust\" { fn f(args: ...); } struct Tail;" =
    some (.parse, .unsupported, ⟨28, 37⟩,
      "variadic parameters require a supported C-family ABI spelling") := by cbv
example : issue "unsafe extern { fn f(mut args: ...); }" =
    some (.parse, .unsupported, ⟨21, 29⟩,
      "mutable bindings are not allowed in foreign function parameters") := by cbv
example : issue "unsafe extern { fn f(r#_: ...); }" =
    some (.lex, .invalidLexeme, ⟨21, 24⟩, "invalid raw identifier") := by cbv
example : issue "unsafe extern { pub(in crate::) static X: u8; } struct Tail;" =
    some (.parse, .expected, ⟨30, 30⟩, "expected visibility path segment") := by cbv
example : issue "unsafe extern { pub(foo) static X: u8; }" =
    some (.parse, .expected, ⟨20, 23⟩,
      "expected crate, self, super, or in as the visibility restriction") := by cbv
example : issue "unsafe extern { safe pub fn f(); }" =
    some (.parse, .expected, ⟨21, 24⟩, "expected a foreign fn or static declaration") := by cbv
example : issue "pub(foo) unsafe extern {}" =
    some (.parse, .expected, ⟨4, 7⟩, "expected crate, self, super, or in as the visibility restriction") := by cbv
example : issue "unsafe extern b\"C\" {}" =
    some (.parse, .unsupported, ⟨14, 18⟩, "expected a string literal for the extern ABI") := by cbv
example : issue "unsafe extern r#\"C\"#suffix {}" =
    some (.parse, .unsupported, ⟨14, 26⟩, "an extern ABI string cannot have a suffix") := by cbv

#guard ["extern {}", "extern \"C\" {}"].all fun source =>
  issue source == some (.parse, .unsupported, ⟨0, 6⟩, "extern blocks require unsafe in Edition 2024")
#guard ["unsafe extern fn f() {}", "unsafe extern \"C\" fn f() {}"].all fun source =>
  issue source == some (.parse, .unsupported, ⟨0, 6⟩, "unsafe extern functions are outside this fragment")

example : issue "safe fn f() {}" =
    some (.parse, .expected, ⟨5, 7⟩, "expected macro invocation bang") := by cbv
example : issue "unsafe mod m {}" =
    some (.parse, .unsupported, ⟨0, 6⟩, "unsafe modules are outside this fragment") := by cbv

#guard ["unsafe fn f() {}", "unsafe trait T {}", "unsafe impl T {}", "unsafe { extern {} }",
    "unsafe r#extern {}"].all fun source =>
  issue source == some (.parse, .expected, ⟨0, 6⟩, "expected simple path segment")

-- A rooted restriction is written syntax even when the module is no ancestor.
#guard match parseItemFile "mod other {} mod m { unsafe extern { pub(in crate::other) fn f(); } }" with
  | .ok ⟨_, _, [⟨_, .modItem _⟩, ⟨_, .modItem ⟨_, _, _, .inline _ _ _ [⟨_, .externBlock block⟩]⟩⟩]⟩ =>
    match block.items with
    | [⟨_, _, _, .function _, _, some (.restrictedIn _ _ _ path _)⟩] =>
      path.head.spelling == "crate" && path.tail.map (·.segment.spelling) == ["other"]
    | _ => false
  | _ => false

#guard ["unsafe extern { pub pub fn f(); }", "unsafe extern { pub() static X: u8; }",
    "unsafe extern { unsafe pub(crate) static mut X: u8; }",
    "unsafe extern { pub #[a] static X: u8; }", "unsafe extern { pub r#safe fn f(); }",
    "unsafe extern { r#pub fn f(); }", "mod m { unsafe extern { pub(in m) fn f(); } }"].all fun source =>
  (issue source).any fun (phase, _, _, _) => phase == .parse

private def lifetimeFile :=
  "#[m] unsafe extern \"C\" { #[n] pub safe fn f<#[a] 'λ, 'r#type: 'λ + 'static +,>" ++
  "(#[b] _: &'r#type u8, #[c] args: ...,) -> &'λ u8 where 'r#type: 'λ+, 'λ:,; fn g(); } struct Tail;"

#guard match parseItemFile lifetimeFile with
  | .ok ⟨_, [], [⟨⟨[memberAttr], none⟩, .externBlock block⟩, ⟨_, .structItem tail⟩]⟩ =>
    match block.items with
    | [⟨_, [declAttr], some (.safe safeSpan), .function header, semi, some (.pub pubSpan)⟩,
        ⟨_, [], none, .function following, nextSemi, none⟩] =>
      memberAttr.span == ⟨0, 4⟩ && declAttr.span == ⟨25, 29⟩ &&
      pubSpan == ⟨30, 33⟩ && safeSpan == ⟨34, 38⟩ && semi == ⟨156, 157⟩ &&
      nextSemi == ⟨164, 165⟩ && tail.span == ⟨168, 180⟩ &&
      following.lifetimeParams.isNone && following.lifetimeWhere.isNone &&
      match header.lifetimeParams, header.lifetimeWhere, header.params, header.variadic, header.returnType with
      | some ⟨openAngle, [⟨⟨[a], first, none⟩, some comma₁⟩,
                          ⟨⟨[], second, some ⟨colon, [⟨bound, some plus₁⟩, ⟨staticBound, some plus₂⟩]⟩⟩,
                           some comma₂⟩], closeAngle⟩,
        some ⟨whereSpan, [⟨⟨subject, ⟨whereColon, [⟨rhs, some plus₃⟩]⟩⟩, some whereComma⟩,
                         ⟨⟨other, ⟨emptyColon, []⟩⟩, some lastComma⟩]⟩,
        [⟨_, .wildcard _, _, .ref _ (some paramLifetime) _ _, some paramComma, [b]⟩],
        some marker, some (arrow, .ref _ (some returnLifetime) _ _) =>
        openAngle == ⟨43, 44⟩ && closeAngle == ⟨79, 80⟩ && a.span == ⟨44, 48⟩ &&
        first.apostropheSpan == ⟨49, 50⟩ && first.nameSpan == ⟨50, 52⟩ && first.spelling == "λ" &&
        comma₁ == ⟨52, 53⟩ && second.span == ⟨54, 61⟩ && second.spelling == "r#type" &&
        colon == ⟨61, 62⟩ && bound.span == ⟨63, 66⟩ && bound.spelling == "λ" &&
        plus₁ == ⟨67, 68⟩ && staticBound.span == ⟨69, 76⟩ && staticBound.spelling == "static" &&
        plus₂ == ⟨77, 78⟩ && comma₂ == ⟨78, 79⟩ &&
        whereSpan == ⟨130, 135⟩ && subject.span == ⟨136, 143⟩ && subject.spelling == "r#type" &&
        whereColon == ⟨143, 144⟩ && rhs.span == ⟨145, 148⟩ && rhs.spelling == "λ" &&
        plus₃ == ⟨148, 149⟩ && whereComma == ⟨149, 150⟩ && other.span == ⟨151, 154⟩ &&
        emptyColon == ⟨154, 155⟩ && lastComma == ⟨155, 156⟩ &&
        b.span == ⟨81, 85⟩ && paramLifetime.span == ⟨90, 97⟩ && paramComma == ⟨100, 101⟩ &&
        marker.outerAttrs.map (·.span) == [⟨102, 106⟩] && marker.span == ⟨107, 116⟩ &&
        marker.commaSpan == some ⟨116, 117⟩ && arrow == ⟨119, 121⟩ && returnLifetime.span == ⟨123, 126⟩
      | _, _, _, _, _ => false
    | _ => false
  | _ => false

#guard match parseItemFile "mod m { unsafe extern { pub(in crate::m) unsafe fn f<>() where; } struct Tail; } struct End;" with
  | .ok ⟨_, [], [⟨_, .modItem ⟨_, _, _, .inline _ _ [] [⟨_, .externBlock block⟩, ⟨_, .structItem tail⟩]⟩⟩,
      ⟨_, .structItem ending⟩]⟩ =>
    match block.items with
    | [⟨_, [], some (.«unsafe» safety), .function header, semi, some (.restrictedIn pubSpan _ _ _ _)⟩] =>
      pubSpan == ⟨24, 27⟩ && safety == ⟨41, 47⟩ && semi == ⟨62, 63⟩ &&
      tail.span == ⟨66, 78⟩ && ending.span == ⟨81, 92⟩ &&
      match header.lifetimeParams, header.lifetimeWhere with
      | some ⟨opening, [], closing⟩, some ⟨whereSpan, []⟩ =>
        opening == ⟨52, 53⟩ && closing == ⟨53, 54⟩ && whereSpan == ⟨57, 62⟩
      | _, _ => false
    | _ => false
  | _ => false

#guard ["extern crate core;", "extern \"C\" fn f() {}", "r#unsafe extern {}", "safe extern {}",
    "unsafe extern crate core;", "unsafe extern ()",
    "unsafe extern { static X: }", "unsafe extern { fn f(x:); }", "unsafe extern { #[a] }",
    "unsafe extern { r#safe fn f(); }", "unsafe extern { unsafe safe fn f(); }",
    "unsafe extern { static r#mut X: u8; }", "unsafe extern { safe }",
    "unsafe extern { fn f(mut x: u8); }", "unsafe extern { fn f(&self); }",
    "unsafe extern { fn f(_: u8, ..., _: u8); }", "unsafe extern { fn f<T>(_: T); }",
    "unsafe extern { fn f((x, _): (u8, u8)); }", "unsafe extern { fn f(_: #[a] u8); }",
    "fn f(_: u8) {}", "trait T { fn f(_: u8); }",
    "fn f(#[a] x: u8) {}", "trait T { fn f(#[a] x: u8); }",
    "unsafe extern { fn f<T>(x: T); }", "unsafe extern { fn f() where T: Copy; }",
    "unsafe extern \"Rust\" { fn f<'a>(#[a] _: &'a u8, #[b] ...) where 'a: 'static; }",
    "mod m { unsafe extern { fn f<'a>() where #[a] 'a: 'static; } } struct Tail;",
    "unsafe extern \"C\" { fn f(x: i32, args: ..., ...); }", "unsafe extern { async fn f(); }",
    "unsafe extern { #![a] type T; }", "unsafe extern { #![a] macro_rules! m { () => {} } }",
    "trait T { unsafe extern {} }", "impl T { unsafe extern {} }"].all fun source =>
  (issue source).any fun (phase, _, _, _) => phase == .parse

example : (parseItemFile "unsafe extern \"C\" {").mapError (fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨19, 19⟩, some ⟨18, 19⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
