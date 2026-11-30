module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Rust trait and impl source regressions -/

namespace Silmaril.Languages.Rust.Frontend

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨⟨bracket + 1, bracket + 2⟩, none, ⟨⟨bracket + 1, bracket + 2⟩, spelling⟩, []⟩, .bare⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix
      "/*é*/ #[o] pub trait r#type { #![i] #[a] #[b] fn r#gen(x: u8) -> u8; fn run() {} } next!{}" =
    .ok (⟨⟨[bareAttr 7 "o"], some (.pub ⟨12, 15⟩)⟩,
      .traitItem ⟨⟨16, 83⟩, ⟨16, 21⟩, ⟨⟨22, 28⟩, "type", true⟩,
        ⟨⟨29, 30⟩, ⟨82, 83⟩, [bareAttr 31 "i" true],
          [⟨⟨[bareAttr 37 "a", bareAttr 42 "b"], none⟩,
            ⟨⟨47, 69⟩, ⟨⟨47, 49⟩, ⟨⟨50, 55⟩, "gen", true⟩, ⟨55, 56⟩, ⟨61, 62⟩,
              [⟨⟨56, 61⟩, ⟨⟨56, 57⟩, ⟨⟨56, 57⟩, "x", false⟩, .immutable⟩,
                .path ⟨59, 61⟩ ⟨⟨59, 61⟩, "u8", false⟩ []⟩],
              some (⟨63, 65⟩, .path ⟨66, 68⟩ ⟨⟨66, 68⟩, "u8", false⟩ [])⟩,
              .declaration ⟨68, 69⟩⟩⟩,
           ⟨⟨[], none⟩, ⟨⟨70, 81⟩, ⟨⟨70, 72⟩, ⟨⟨73, 76⟩, "run", false⟩, ⟨76, 77⟩, ⟨77, 78⟩,
             [], none⟩, .definition ⟨79, 80⟩ ⟨80, 81⟩ ⟨⟨79, 81⟩, [], none⟩⟩⟩]⟩⟩⟩,
      [.leaf ⟨84, 88⟩ (.word "next"), .leaf ⟨88, 89⟩ (.punct '!' .alone),
        .group .brace ⟨89, 90⟩ ⟨90, 91⟩ []]) := by cbv

example : itemPrefix "impl api::Tr for T {};" =
    .ok (⟨⟨[], none⟩, .implItem ⟨⟨0, 21⟩, ⟨0, 4⟩,
        some ⟨.multiPath ⟨5, 12⟩
          ⟨⟨⟨⟨5, 8⟩, "api", false⟩, none⟩, ⟨⟨8, 10⟩, ⟨⟨⟨10, 12⟩, "Tr", false⟩, none⟩⟩, []⟩,
          ⟨13, 16⟩⟩,
        .path ⟨17, 18⟩ ⟨⟨17, 18⟩, "T", false⟩ [], ⟨⟨19, 20⟩, ⟨20, 21⟩, [], []⟩⟩⟩,
      [.leaf ⟨21, 22⟩ (.punct ';' .alone)]) := by cbv

#guard match parseItemFile ("mod m { trait Empty {} impl S {} " ++
    "impl a::S { #![a] /// make\n pub(crate) fn new(x: u8) -> u8 { x } } " ++
    "impl a::Tr for a::S { fn run() {} } } r#trait!{} r#impl!{}") with
  | .ok ⟨_, _, [⟨_, .modItem ⟨_, _, _, .inline _ _ []
      [⟨_, .traitItem ⟨_, _, _, ⟨_, _, [], []⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, none, .path .., ⟨_, _, [], []⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, none, .multiPath .., ⟨_, _, [_],
         [⟨⟨[doc], some (.restricted _ _ .crate _ _)⟩, ⟨_, _, .definition _ _ block⟩⟩]⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, some _, .multiPath .., ⟨_, _, [],
         [⟨_, ⟨_, _, .definition ..⟩⟩]⟩⟩⟩]⟩⟩, ⟨_, .macroItem _⟩, ⟨_, .macroItem _⟩]⟩ =>
    doc.path.head.spelling == "doc" && (match block.tail with
      | some (.path _ name []) => name.text == "x"
      | _ => false)
  | _ => false

-- These visibility prefixes parse in Rust 1.85 and fail later with E0449.
#guard match parseItemFile "pub impl S {} trait T { pub fn f(); } impl T for S { pub(super) fn f() {} }" with
  | .ok ⟨_, _, [⟨⟨[], some (.pub _)⟩, .implItem _⟩,
      ⟨_, .traitItem ⟨_, _, _, ⟨_, _, [], [⟨⟨[], some (.pub _)⟩, _⟩]⟩⟩⟩,
      ⟨_, .implItem ⟨_, _, some _, _, ⟨_, _, [], [⟨⟨[], some (.restricted _ _ .super _ _)⟩, _⟩]⟩⟩⟩]⟩ =>
    true
  | _ => false

private def isParseError (source : String) : Bool :=
  match parseItemFile source with
  | .error d => d.phase == .parse
  | .ok _ => false

#guard ([
  "impl S { fn f(); }", "impl T for S { fn f(); }", "trait T { fn f() }",
  "trait T { fn f() {} ; }", "trait T;", "trait T { #[a] }",
  "impl S { fn f() {} #![a] }", "trait T { #[a] #![b] fn f(); }",
  "trait T { fn f(&self); }", "impl S { fn f(self: S) {} }",
  "trait T { fn f<T>(); }", "trait T<A> {}", "trait T: Super {}", "trait T where T: B {}",
  "impl<T> S {}", "impl S<> {}", "impl a::S<T> {}", "impl Tr<> for S {}", "impl Tr for a<A>::S {}",
  "impl &S {}", "impl () {}", "impl ::S {}", "impl crate::S {}", "impl Tr for {}", "impl S where S: T {}",
  "unsafe impl T for S {}", "unsafe trait T {}", "impl !T for S {}",
  "trait T { const fn f(); }", "impl S { const C: u8 = 0; }", "trait T { type A; }",
  "impl S { fn f() { const {} } }", "impl S { fn f() { value!() } }",
  "trait T { m!{} }", "impl S!{}", "impl!{}", "trait!{}"].all isParseError)

-- A missing terminator inside the body is diagnosed at its closing brace.
#guard match parseItemFile "trait T {fn f()} mod m {}" with
  | .error d => d.code == .expected && d.span == ⟨15, 15⟩
  | .ok _ => false

end Silmaril.Languages.Rust.Frontend
