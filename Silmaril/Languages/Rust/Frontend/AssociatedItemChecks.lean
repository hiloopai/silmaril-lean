module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.String.Slice.Basic
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Frontend.Defs
import Silmaril.Languages.Rust.Grammar.AssociatedItem.Thms
import Silmaril.Languages.Rust.Grammar.AssociatedHead.Thms
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import Silmaril.Languages.Rust.Grammar.MacroInvocation.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Source.Defs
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
  "trait T { fn f<T>(); }", "trait T: Super {}",
  "impl &S {}", "impl () {}", "impl ::S {}", "impl crate::S {}", "impl Tr for {}",
  "unsafe impl T for S {}", "unsafe trait T {}", "impl !T for S {}",
  "trait T { const fn f(); }", "impl S { const C: u8 = 0; }", "trait T { type A; }",
  "impl S { fn f() { const {} } }", "impl S { fn f() { value!() } }",
  "trait T { m!{} }", "impl S!{}", "impl!{}", "trait!{}"].all isParseError)

private def rejectsImplHeaderType (before ty after : String) : Bool :=
  match parseItemFile (before ++ ty ++ after) with
  | .error d => d.phase == .parse && d.code == .unsupported &&
      d.span == ⟨before.utf8ByteSize, before.utf8ByteSize + ty.utf8ByteSize⟩
  | .ok _ => false

#guard ["(T)", "(T,)", "[T]", "[T; 1]", "*const T", "*mut T", "<T>::A", "<T as Tr>::A"].all fun ty =>
  rejectsImplHeaderType "impl " ty " {}" &&
  rejectsImplHeaderType "impl " ty " for T {}" &&
  rejectsImplHeaderType "impl Tr for " ty " {}"

-- A missing terminator inside the body is diagnosed at its closing brace.
#guard match parseItemFile "trait T {fn f()} mod m {}" with
  | .error d => d.code == .expected && d.span == ⟨15, 15⟩
  | .ok _ => false

private def orderedPrefix (source : String) : Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseOrderedAssociatedItemPrefix stream.eofByte stream.trees

private def identAt (a b : Nat) (text : String) : Ident := ⟨⟨a, b⟩, text, false⟩
private def typeAt (a b : Nat) (text : String) : Ty := .path ⟨a, b⟩ (identAt a b text) []

private def emptyFnHead (start nm : Nat) (text : String) : AssociatedFnHeader :=
  ⟨⟨start, start + 2⟩, identAt nm (nm + 1) text,
    ⟨nm + 1, nm + 2⟩, ⟨nm + 2, nm + 3⟩, [], none⟩

private def emptyFnDef (start nm brace : Nat) (text : String) : AssociatedFn :=
  ⟨⟨start, brace + 2⟩, emptyFnHead start nm text,
    .definition ⟨brace, brace + 1⟩ ⟨brace + 1, brace + 2⟩ ⟨⟨brace, brace + 2⟩, [], none⟩⟩

private def undecorated {α : Type} (a : α) : Decorated α := ⟨⟨[], none⟩, a⟩

private def mixedTraitBody : OrderedAssociatedBody :=
  ⟨⟨8, 9⟩, ⟨47, 48⟩, [bareAttr 10 "i" true],
    [undecorated (.function ⟨⟨16, 23⟩, emptyFnHead 16 19 "f", .declaration ⟨22, 23⟩⟩),
     ⟨⟨[bareAttr 24 "a"], none⟩, .typeItem ⟨⟨29, 36⟩, ⟨29, 33⟩, identAt 34 35 "A", .required ⟨35, 36⟩⟩⟩,
     undecorated (.function (emptyFnDef 37 40 44 "g"))]⟩

example : orderedPrefix "trait T { #![i] fn f(); #[a] type A; fn g() {} } tail!{}" =
    .ok (undecorated ⟨.traitItem ⟨⟨0, 48⟩, ⟨0, 5⟩, identAt 6 7 "T", mixedTraitBody.functionsOnly⟩,
        mixedTraitBody.members⟩,
      [.leaf ⟨49, 53⟩ (.word "tail"), .leaf ⟨53, 54⟩ (.punct '!' .alone), .group .brace ⟨54, 55⟩ ⟨55, 56⟩ []]) := by cbv

private def mixedImplBody : OrderedAssociatedBody :=
  ⟨⟨13, 14⟩, ⟨48, 49⟩, [],
    [undecorated (.function (emptyFnDef 15 18 22 "f")),
     undecorated (.typeItem ⟨⟨25, 37⟩, ⟨25, 29⟩, identAt 30 31 "A",
       .definition ⟨32, 33⟩ (typeAt 34 36 "u8") ⟨36, 37⟩⟩),
     undecorated (.function (emptyFnDef 38 41 45 "g"))]⟩

example : orderedPrefix "impl T for S { fn f() {} type A = u8; fn g() {} } more!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 49⟩, ⟨0, 4⟩, some ⟨typeAt 5 6 "T", ⟨7, 10⟩⟩,
        typeAt 11 12 "S", mixedImplBody.functionsOnly⟩, mixedImplBody.members⟩,
      [.leaf ⟨50, 54⟩ (.word "more"), .leaf ⟨54, 55⟩ (.punct '!' .alone), .group .brace ⟨55, 56⟩ ⟨56, 57⟩ []]) := by cbv

private def requiredTrees : List TokenTree :=
  [.leaf ⟨1, 5⟩ (.word "type"), .leaf ⟨6, 7⟩ (.word "A"), .leaf ⟨7, 8⟩ (.punct ';' .alone)]

private def requiredItem : Decorated AssociatedItem := undecorated
  (.typeItem ⟨⟨1, 8⟩, ⟨1, 5⟩, identAt 6 7 "A", .required ⟨7, 8⟩⟩)

example (suffix : List TokenTree) : Grammar.parseOrderedAssociatedBodyPrefix .traitDecl 9
    (.group .brace ⟨0, 1⟩ ⟨8, 9⟩ requiredTrees :: suffix) =
    .ok (⟨⟨0, 1⟩, ⟨8, 9⟩, [], [requiredItem]⟩, suffix) := by
  apply Grammar.parseOrderedAssociatedBodyPrefix_iff.mpr
  refine .brace (children := requiredTrees) ?_
  unfold requiredItem undecorated
  refine Grammar.AssociatedEntries.member (next := []) (fuel := 3) (by simp [requiredTrees]) (by cbv) ?_ (.done (by cbv))
  apply Grammar.AssociatedMemberPrefix.typeItem (keyword := ⟨1, 5⟩) (suffix := requiredTrees.drop 1)
  · cbv
  · apply Grammar.AssociatedTypePrefix.required (semi := ⟨7, 8⟩) (spacing := .alone)
    cbv

example : (Grammar.ItemSequence.contents "trait or impl body" 8 (Grammar.parseAssociatedMemberPrefix .traitDecl 8)
    1 requiredTrees [] [] []).mapError (fun d => (d.phase, d.code, d.span)) =
    .error (.parse, .unsupported, ⟨8, 8⟩) := by cbv
example : Grammar.ItemSequence.contents "trait or impl body" 8 (Grammar.parseAssociatedMemberPrefix .traitDecl 8)
    2 requiredTrees [] [] [] = .ok ([], [requiredItem]) := by cbv

private def orderedIssue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match orderedPrefix source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : orderedIssue "trait T { type A }" = some (.parse, .expected, ⟨17, 17⟩, "expected ;") := by cbv
example : orderedIssue "impl T for S { type A = u8 }" = some (.parse, .expected, ⟨27, 27⟩, "expected ;") := by cbv
example : orderedIssue "trait T { type A = u8; }" = some (.parse, .expected, ⟨17, 18⟩, "expected ;") := by cbv
example : orderedIssue "impl T for S { type A; }" = some (.parse, .expected, ⟨21, 22⟩, "expected =") := by cbv
example : orderedIssue "impl S { type A = u8; }" = some (.parse, .unsupported, ⟨9, 13⟩,
    "inherent associated types are outside this fragment") := by cbv
example : orderedIssue "trait T { type A; #![a] }" = some (.parse, .unsupported, ⟨18, 23⟩,
    "inner attributes are supported only at the beginning of a trait or impl body") := by cbv

example : ["impl T for S { type A = }", "trait T { #[a] }", "trait T { pub type A; }",
    "trait T { type A<X>; }", "trait T { type A: Copy; }",
    "trait T { r#type A; }", "impl T for { type A = u8; }", "impl T for &S { type A = u8; }",
    "impl ::T for S { type A = u8; }", "type A = u8;", "mod m { trait T { type A; } }"].all
      (fun source => !(orderedPrefix source).isOk) = true := by cbv

-- The opt-in header adapter still uses the existing parameterized and generic branches.
example : ["trait T<X> { type A; }", "impl<X> T for S<X> { type A = X; }",
    "impl T<u8> for S { type A = u8; }"].all (fun source => (orderedPrefix source).isOk) = true := by cbv

private def projectOrdered (source : String) : Except Diagnostic (Decorated Item × List TokenTree) :=
  (orderedPrefix source).map fun (item, suffix) => (⟨item.decoration, item.value.headerAndFunctions⟩, suffix)

example : projectOrdered "trait T { #![i] #[a] fn f(); fn g() {} } tail!{}" =
    itemPrefix "trait T { #![i] #[a] fn f(); fn g() {} } tail!{}" := by cbv
example : projectOrdered "impl<X> T for S<X> { #[a] fn f() {} } tail!{}" =
    itemPrefix "impl<X> T for S<X> { #[a] fn f() {} } tail!{}" := by cbv
example : (parseItemFile "mod m { trait T { type A; } }").isOk = false := by cbv
example : (parseFile "trait T { type A; }").isOk = false := by cbv

private def macroAt (name : String) (start closing : Nat) (delimiter : Delimiter)
    (children : List TokenTree) (semi : Option Span) : AssociatedItem :=
  .macroItem ⟨⟨⟨start, closing + 1⟩,
    ⟨⟨start, start + 1⟩, none, ⟨⟨start, start + 1⟩, name⟩, []⟩,
    ⟨start + 1, start + 2⟩, ⟨delimiter, ⟨start + 2, start + 3⟩, ⟨closing, closing + 1⟩, children⟩⟩, semi⟩

private def traitMacroBody : OrderedAssociatedBody :=
  ⟨⟨8, 9⟩, ⟨62, 63⟩, [],
    [⟨⟨[bareAttr 10 "m"], none⟩, .macroItem
        ⟨⟨⟨15, 31⟩, ⟨⟨15, 27⟩, none, ⟨⟨15, 19⟩, "path"⟩,
          [⟨⟨19, 21⟩, ⟨⟨21, 27⟩, "r#type"⟩⟩]⟩, ⟨27, 28⟩,
          ⟨.paren, ⟨28, 29⟩, ⟨30, 31⟩, [.leaf ⟨29, 30⟩ (.word "x")]⟩⟩, some ⟨31, 32⟩⟩⟩,
     undecorated (.function ⟨⟨33, 40⟩, emptyFnHead 33 36 "f", .declaration ⟨39, 40⟩⟩),
     undecorated (.typeItem ⟨⟨41, 48⟩, ⟨41, 45⟩, identAt 46 47 "A", .required ⟨47, 48⟩⟩),
     undecorated (macroAt "n" 49 53 .bracket [.leaf ⟨52, 53⟩ (.word "y")] (some ⟨54, 55⟩)),
     undecorated (macroAt "k" 56 60 .brace [.leaf ⟨59, 60⟩ (.word "z")] none)]⟩

private def tailMacro (start : Nat) : List TokenTree :=
  [.leaf ⟨start, start + 4⟩ (.word "tail"), .leaf ⟨start + 4, start + 5⟩ (.punct '!' .alone),
    .group .brace ⟨start + 5, start + 6⟩ ⟨start + 6, start + 7⟩ []]

example : orderedPrefix "trait T { #[m] path::r#type!(x); fn f(); type A; n![y]; k!{z} } tail!{}" =
    .ok (undecorated ⟨.traitItem ⟨⟨0, 63⟩, ⟨0, 5⟩, identAt 6 7 "T", traitMacroBody.functionsOnly⟩,
      traitMacroBody.members⟩, tailMacro 64) := by cbv

private def implMacroBody : OrderedAssociatedBody :=
  ⟨⟨13, 14⟩, ⟨50, 51⟩, [],
    [undecorated (.function (emptyFnDef 15 18 22 "f")),
     undecorated (macroAt "m" 25 29 .bracket [.leaf ⟨28, 29⟩ (.word "x")] (some ⟨30, 31⟩)),
     undecorated (.typeItem ⟨⟨32, 44⟩, ⟨32, 36⟩, identAt 37 38 "A", .definition ⟨39, 40⟩ (typeAt 41 43 "u8") ⟨43, 44⟩⟩),
     undecorated (macroAt "n" 45 48 .brace [] none)]⟩

example : orderedPrefix "impl T for S { fn f() {} m![x]; type A = u8; n!{} } tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 51⟩, ⟨0, 4⟩, some ⟨typeAt 5 6 "T", ⟨7, 10⟩⟩,
      typeAt 11 12 "S", implMacroBody.functionsOnly⟩, implMacroBody.members⟩, tailMacro 52) := by cbv

private def inherentMacroBody : OrderedAssociatedBody :=
  ⟨⟨7, 8⟩, ⟨29, 30⟩, [], [⟨⟨[bareAttr 9 "m"], none⟩, macroAt "m" 14 17 .brace [] none⟩,
    undecorated (.function (emptyFnDef 19 22 26 "f"))]⟩

example : orderedPrefix "impl S { #[m] m!{} fn f() {} } tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 30⟩, ⟨0, 4⟩, none, typeAt 5 6 "S", inherentMacroBody.functionsOnly⟩,
      inherentMacroBody.members⟩, tailMacro 31) := by cbv

private def braceMacroTrees : List TokenTree :=
  [.leaf ⟨1, 2⟩ (.word "m"), .leaf ⟨2, 3⟩ (.punct '!' .alone), .group .brace ⟨3, 4⟩ ⟨4, 5⟩ []]

example (suffix : List TokenTree) : Grammar.parseAssociatedMemberPrefix .inherentImpl 7 [] (braceMacroTrees ++ suffix) =
    .ok (undecorated (macroAt "m" 1 4 .brace [] none), suffix) := by
  apply Grammar.parseAssociatedMemberPrefix_iff.mpr
  unfold undecorated macroAt
  refine Grammar.AssociatedMemberPrefix.macroItem (head := braceMacroTrees ++ suffix) (afterGroup := suffix)
    (by rfl) (by simp [braceMacroTrees]) (by simp [braceMacroTrees]) (by simp [braceMacroTrees]) ?_ .brace
  exact Grammar.parseBareMacroInvocationPrefix_sound (eofByte := 7) (by cbv)

example : (Grammar.ItemSequence.contents "trait or impl body" 5 (Grammar.parseAssociatedMemberPrefix .traitDecl 5)
    1 braceMacroTrees [] [] []).mapError (fun d => (d.phase, d.code, d.span)) =
    .error (.parse, .unsupported, ⟨5, 5⟩) := by cbv
example : Grammar.ItemSequence.contents "trait or impl body" 5 (Grammar.parseAssociatedMemberPrefix .traitDecl 5)
    2 braceMacroTrees [] [] [] = .ok ([], [undecorated (macroAt "m" 1 4 .brace [] none)]) := by cbv

example : orderedIssue "trait T { m!() }" = some (.parse, .expected, ⟨15, 15⟩, "expected ; after macro invocation") := by cbv
example : orderedIssue "trait T { pub m!{} }" = some (.parse, .unsupported, ⟨10, 13⟩,
    "visibility is not allowed on macro invocation items") := by cbv
example : ["impl S { m!{}; }", "trait T { m! }", "trait T { m![] }", "trait T { m!{} #![x] }",
    "trait T { macro_rules! m {} }", "trait T { fn!{} }", "trait T { type!{} }", "trait T { let m = n!(); }",
    "impl T for &S { m!{} }", "trait T { struct S; }", "mod m { trait T { m!{} } }"].all
      (fun source => !(orderedPrefix source).isOk) = true := by cbv
example : (parseItemFile "trait T { m!{} } impl S { n!(); }").isOk = false := by cbv
example : projectOrdered "impl S { fn f() {} } tail!{}" = itemPrefix "impl S { fn f() {} } tail!{}" := by cbv

private def constAt (name : String) (start : Nat) (semi : Span) (body : AssociatedConstBody) : AssociatedItem :=
  .constItem ⟨⟨start, semi.endByte⟩, ⟨start, start + 5⟩, identAt (start + 6) (start + 7) name,
    ⟨start + 7, start + 8⟩, typeAt (start + 9) (start + 11) "u8", body⟩

private def traitConstBody : OrderedAssociatedBody :=
  ⟨⟨8, 9⟩, ⟨66, 67⟩, [],
    [⟨⟨[bareAttr 10 "a"], none⟩, constAt "N" 15 ⟨26, 27⟩ (.required ⟨26, 27⟩)⟩,
     undecorated (macroAt "m" 28 31 .brace [] none),
     undecorated (constAt "D" 33 ⟨48, 49⟩ (.initialized ⟨45, 46⟩ (.natLit ⟨47, 48⟩ "7") ⟨48, 49⟩)),
     undecorated (.function ⟨⟨50, 57⟩, emptyFnHead 50 53 "f", .declaration ⟨56, 57⟩⟩),
     undecorated (.typeItem ⟨⟨58, 65⟩, ⟨58, 62⟩, identAt 63 64 "A", .required ⟨64, 65⟩⟩)]⟩

example : orderedPrefix "trait T { #[a] const N: u8; m!{} const D: u8 = 7; fn f(); type A; } tail!{}" =
    .ok (undecorated ⟨.traitItem ⟨⟨0, 67⟩, ⟨0, 5⟩, identAt 6 7 "T", traitConstBody.functionsOnly⟩,
      traitConstBody.members⟩, tailMacro 68) := by cbv

private def implConstBody : OrderedAssociatedBody :=
  ⟨⟨13, 14⟩, ⟨43, 44⟩, [],
    [undecorated (constAt "N" 15 ⟨31, 32⟩ (.initialized ⟨27, 28⟩ (.natLit ⟨29, 31⟩ "42") ⟨31, 32⟩)),
     undecorated (.function (emptyFnDef 33 36 40 "f"))]⟩

example : orderedPrefix "impl T for S { const N: u8 = 42; fn f() {} } tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 44⟩, ⟨0, 4⟩, some ⟨typeAt 5 6 "T", ⟨7, 10⟩⟩,
      typeAt 11 12 "S", implConstBody.functionsOnly⟩, implConstBody.members⟩, tailMacro 45) := by cbv

example : orderedPrefix "impl S { pub const N: u8 = 1; } tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 31⟩, ⟨0, 4⟩, none, typeAt 5 6 "S", ⟨⟨7, 8⟩, ⟨30, 31⟩, [], []⟩⟩,
      [⟨⟨[], some (.pub ⟨9, 12⟩)⟩,
        constAt "N" 13 ⟨28, 29⟩ (.initialized ⟨25, 26⟩ (.natLit ⟨27, 28⟩ "1") ⟨28, 29⟩)⟩]⟩, tailMacro 32) := by cbv

private def constTrees : List TokenTree :=
  [.leaf ⟨0, 5⟩ (.word "const"), .leaf ⟨6, 7⟩ (.word "N"), .leaf ⟨7, 8⟩ (.punct ':' .alone),
    .leaf ⟨9, 11⟩ (.word "u8"), .leaf ⟨12, 13⟩ (.punct '=' .alone), .leaf ⟨14, 15⟩ (.decimal "1"),
    .leaf ⟨15, 16⟩ (.punct ';' .alone)]

example (suffix : List TokenTree) : Grammar.parseAssociatedMemberPrefix .traitImpl 16 [] (constTrees ++ suffix) =
    .ok (undecorated (constAt "N" 0 ⟨15, 16⟩ (.initialized ⟨12, 13⟩ (.natLit ⟨14, 15⟩ "1") ⟨15, 16⟩)), suffix) := by
  apply Grammar.parseAssociatedMemberPrefix_iff.mpr
  unfold undecorated constAt
  refine Grammar.AssociatedMemberPrefix.constItem (tail := constTrees.tail ++ suffix) (by rfl) (Or.inr rfl) ?_
  refine Grammar.AssociatedConstPrefix.written (spacing := .alone) (afterColon := constTrees.drop 3 ++ suffix)
    (afterType := constTrees.drop 4 ++ suffix) ?_ (by rfl) ?_ (Grammar.AssociatedConstEnd.initialized
      (eqSpacing := .alone) (semiSpacing := .alone))
  · cbv
  · cbv

example : (Grammar.ItemSequence.contents "trait or impl body" 16 (Grammar.parseAssociatedMemberPrefix .traitImpl 16)
    1 constTrees [] [] []).mapError (fun d => (d.code, d.span)) = .error (.unsupported, ⟨16, 16⟩) := by cbv
example : Grammar.ItemSequence.contents "trait or impl body" 16 (Grammar.parseAssociatedMemberPrefix .traitImpl 16)
    2 constTrees [] [] [] = .ok ([], [undecorated (constAt "N" 0 ⟨15, 16⟩
      (.initialized ⟨12, 13⟩ (.natLit ⟨14, 15⟩ "1") ⟨15, 16⟩))]) := by cbv

example : orderedIssue "trait T { const N: u8 = 1 }" = some (.parse, .expected, ⟨26, 26⟩, "expected ;") := by cbv
example : orderedIssue "impl T for S { const N: u8; }" = some (.parse, .expected, ⟨26, 27⟩, "expected =") := by cbv
example : orderedIssue "trait T { const N: u8 = }" =
    some (.parse, .expected, ⟨24, 24⟩, "expected unsuffixed decimal initializer") := by cbv
example : orderedIssue "trait T { const!{} }" = some (.parse, .expected, ⟨15, 16⟩, "expected identifier") := by cbv
example : orderedIssue "trait T { const fn f(); }" = some (.parse, .expected, ⟨16, 18⟩, "expected identifier") := by cbv
example : ["impl S { const N: u8; }", "trait T { pub const N: u8; }", "impl T for S { pub const N: u8 = 1; }",
    "trait T { const N u8; }", "trait T { const N:::std::primitive::u8; }", "trait T { const N: ; }",
    "trait T { const N: u8 = 1u8; }",
    "trait T { const N: u8 = 1 + 2; }", "trait T { const N: u8 = 1(); }", "trait T { const N: u8 = (1); }",
    "trait T { const!{} }", "trait T { const fn f(); }", "trait T { const async fn f() {} }",
    "impl T for S { const fn f() {} }", "impl S { pub const fn f() {} }", "const N: u8 = 1;"].all
      (fun source => !(orderedPrefix source).isOk) = true := by cbv
example : (orderedPrefix "trait T { r#const!{} const r#fn: u8; const R:&u8; }").isOk = true := by cbv
example : (parseItemFile "trait T { const N: u8; }").isOk = false := by cbv
example : (parseItemFile "impl S { const N: u8 = 1; }").isOk = false := by cbv

private def emptyWhere (start : Nat) : WhereClause :=
  ⟨⟨start, start + 5⟩, ⟨start, start + 5⟩, []⟩

private def traitWhereFn : AssociatedFn := ⟨⟨16, 23⟩, emptyFnHead 16 19 "f", .declaration ⟨22, 23⟩⟩

private def traitWhereItem : Item :=
  .genericTraitItem ⟨⟨0, 25⟩, ⟨0, 5⟩, identAt 6 7 "T", none, some (emptyWhere 8),
    ⟨⟨14, 15⟩, ⟨24, 25⟩, [], [undecorated traitWhereFn]⟩⟩

example : itemPrefix "trait T where { fn f(); } tail!{}" =
    .ok (undecorated traitWhereItem, tailMacro 26) ∧
    orderedPrefix "trait T where { fn f(); } tail!{}" =
      .ok (undecorated ⟨traitWhereItem, [undecorated (.function traitWhereFn)]⟩, tailMacro 26) := by
  constructor <;> cbv

private def positiveWhereItem : Item :=
  .genericTraitImplItem ⟨⟨0, 32⟩, ⟨0, 4⟩, none,
    ⟨typeAt 5 6 "T", [.leaf ⟨5, 6⟩ (.word "T")]⟩, ⟨7, 10⟩,
    ⟨typeAt 11 12 "S", [.leaf ⟨11, 12⟩ (.word "S")]⟩, some (emptyWhere 13),
    ⟨⟨19, 20⟩, ⟨31, 32⟩, [], [undecorated (emptyFnDef 21 24 28 "f")]⟩⟩

example : itemPrefix "impl T for S where { fn f() {} } tail!{}" =
    .ok (undecorated positiveWhereItem, tailMacro 33) ∧
    orderedPrefix "impl T for S where { fn f() {} } tail!{}" =
      .ok (undecorated ⟨positiveWhereItem, [undecorated (.function (emptyFnDef 21 24 28 "f"))]⟩, tailMacro 33) := by
  constructor <;> cbv

private def inherentWhereItem : Item :=
  .genericImplItem ⟨⟨0, 26⟩, ⟨0, 4⟩, none,
    ⟨typeAt 5 6 "S", [.leaf ⟨5, 6⟩ (.word "S")]⟩, some (emptyWhere 7),
    ⟨⟨13, 14⟩, ⟨25, 26⟩, [], [undecorated (emptyFnDef 15 18 22 "f")]⟩⟩

example : itemPrefix "impl S where { fn f() {} } tail!{}" =
    .ok (undecorated inherentWhereItem, tailMacro 27) ∧
    orderedPrefix "impl S where { fn f() {} } tail!{}" =
      .ok (undecorated ⟨inherentWhereItem, [undecorated (.function (emptyFnDef 15 18 22 "f"))]⟩, tailMacro 27) := by
  constructor <;> cbv

private def headerIssue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match itemPrefix source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | _ => none

example : headerIssue "impl T for {} tail!{}" = some (.parse, .expected, ⟨11, 13⟩, "expected identifier") ∧
    orderedIssue "impl T for {} tail!{}" = some (.parse, .expected, ⟨11, 13⟩, "expected identifier") := by
  constructor <;> cbv

example : headerIssue "impl T for S where S {} tail!{}" = some (.parse, .expected, ⟨21, 23⟩, "expected :") ∧
    orderedIssue "impl T for S where S {} tail!{}" = some (.parse, .expected, ⟨21, 23⟩, "expected :") := by
  constructor <;> cbv

example : headerIssue "impl S where S {} tail!{}" = some (.parse, .expected, ⟨15, 17⟩, "expected :") ∧
    orderedIssue "impl S where S {} tail!{}" = some (.parse, .expected, ⟨15, 17⟩, "expected :") := by
  constructor <;> cbv

example : headerIssue "trait T where T {} tail!{}" = some (.parse, .expected, ⟨16, 18⟩, "expected :") ∧
    orderedIssue "trait T where T {} tail!{}" = some (.parse, .expected, ⟨16, 18⟩, "expected :") := by
  constructor <;> cbv

-- A valid head does not change kind/mode to rescue a misplaced member.
example : ["impl T for S where { fn f(); }", "impl S where { fn f(); }"].all
    (fun s => (headerIssue s).isSome && headerIssue s == orderedIssue s) = true := by cbv
example : orderedIssue "trait T where { type A = u8; }" = some (.parse, .expected, ⟨23, 24⟩, "expected ;") := by cbv
example : orderedIssue "impl T for S where { type A; }" = some (.parse, .expected, ⟨27, 28⟩, "expected =") := by cbv
example : orderedIssue "impl S where { type A = u8; }" = some (.parse, .unsupported, ⟨15, 19⟩,
    "inherent associated types are outside this fragment") := by cbv

private def headProbe {α : Type} (parse : Nat → List TokenTree → Except Diagnostic (α × List TokenTree))
    (source : String) : Except Diagnostic (α × List TokenTree) := do
  let stream ← tokenize source
  parse stream.eofByte stream.trees.tail

private def implHeadShape (source : String) : Except Diagnostic (Grammar.ImplHeadKind × AssociatedItemMode) :=
  (headProbe Grammar.parseImplHeadPrefix source).map fun (head, _) => (head.kind, head.mode)

example : implHeadShape "impl<T> Tr<T> for S<T> {}" = .ok (.generic, .traitImpl) := by cbv
example : implHeadShape "impl<T> S<T> {}" = .ok (.generic, .inherentImpl) := by cbv
example : implHeadShape "impl Tr<T> for S {}" = .ok (.parameterized, .traitImpl) := by cbv
example : implHeadShape "impl S<T> {}" = .ok (.parameterized, .inherentImpl) := by cbv
example : implHeadShape "impl Tr for S {}" = .ok (.plain, .traitImpl) := by cbv
example : implHeadShape "impl S {}" = .ok (.plain, .inherentImpl) := by cbv

private def braceAndTail : List TokenTree := .group .brace ⟨12, 13⟩ ⟨13, 14⟩ [] :: tailMacro 15
private def plainSelfStart : List TokenTree := .leaf ⟨11, 12⟩ (.word "S") :: braceAndTail
private def plainTraitStart : List TokenTree :=
  .leaf ⟨5, 6⟩ (.word "T") :: .leaf ⟨7, 10⟩ (.word "for") :: plainSelfStart

example : Grammar.parseImplHeadPrefix 22 plainTraitStart = .ok
    (⟨none, plainTraitStart, some ⟨typeAt 5 6 "T", ⟨7, 10⟩⟩, typeAt 11 12 "S", plainSelfStart, none, .plain⟩,
      braceAndTail) := by cbv

-- These are this profile's exclusions, not all rustc syntax errors.
example : ["impl ::S {}", "impl crate::S {}", "impl ::pkg::Tr for S {}", "impl Tr for crate::S {}",
    "impl Tr for &S {}", "impl Tr for <S as A>::B {}", "impl<T> ::pkg::S<T> {}"].all
    (fun s => (headerIssue s).isSome && headerIssue s == orderedIssue s) = true := by cbv

private def lowWhereFuel : Except Diagnostic (Grammar.ImplHead × List TokenTree) := do
  let stream ← tokenize "impl S where S: T, {}"
  Grammar.parseImplHeadPrefix 0 stream.trees.tail

-- Deliberately artificial EOF to exercise the existing `eofByte + 1` budget.
example : lowWhereFuel.mapError (fun d => (d.code, d.span, d.message)) =
    .error (.unsupported, ⟨19, 21⟩, "generics parser recursion budget exhausted") := by cbv
example : implHeadShape "impl S where S: T, {}" = .ok (.generic, .inherentImpl) := by cbv

private def rootedOrdered (source : String) : Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseRootedOrderedAssociatedItemPrefix stream.eofByte stream.trees

private def pathId (a b : Nat) (name : String) : PathSegment Ty PathName := ⟨.ident (identAt a b name), none⟩
private def pathKw (a b : Nat) (name : PathKeyword) : PathSegment Ty PathName := ⟨.keyword ⟨a, b⟩ name, none⟩
private def crateSelfTy (start : Nat) : Ty :=
  .sourcePath ⟨⟨start, start + 8⟩, none, pathKw start (start + 5) .crate,
    [⟨⟨start + 5, start + 7⟩, pathId (start + 7) (start + 8) "S"⟩]⟩

example : rootedOrdered "#[a] impl crate::S { pub const N: u8 = 1; } tail!{}" =
    .ok (⟨⟨[bareAttr 0 "a"], none⟩, ⟨.implItem ⟨⟨5, 43⟩, ⟨5, 9⟩, none, crateSelfTy 10,
      ⟨⟨19, 20⟩, ⟨42, 43⟩, [], []⟩⟩,
      [⟨⟨[], some (.pub ⟨21, 24⟩)⟩, constAt "N" 25 ⟨40, 41⟩
        (.initialized ⟨37, 38⟩ (.natLit ⟨39, 40⟩ "1") ⟨40, 41⟩)⟩]⟩⟩, tailMacro 44) := by cbv

-- This shape parses independently of whether a crate called `S` resolves.
example : rootedOrdered "impl ::S {} tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 11⟩, ⟨0, 4⟩, none,
      .sourcePath ⟨⟨5, 8⟩, some ⟨5, 7⟩, pathId 7 8 "S", []⟩, ⟨⟨9, 10⟩, ⟨10, 11⟩, [], []⟩⟩,
      []⟩, tailMacro 12) := by cbv

private def rootedTraitTy : Ty :=
  .sourcePath ⟨⟨5, 14⟩, some ⟨5, 7⟩, pathId 7 10 "pkg", [⟨⟨10, 12⟩, pathId 12 14 "Tr"⟩]⟩

private def rootedTypeMember : Decorated AssociatedItem :=
  undecorated (.typeItem ⟨⟨23, 35⟩, ⟨23, 27⟩, identAt 28 29 "A", .definition ⟨30, 31⟩ (typeAt 32 34 "u8") ⟨34, 35⟩⟩)

example : rootedOrdered "impl ::pkg::Tr for S { type A = u8; fn f() {} } tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 47⟩, ⟨0, 4⟩, some ⟨rootedTraitTy, ⟨15, 18⟩⟩, typeAt 19 20 "S",
      ⟨⟨21, 22⟩, ⟨46, 47⟩, [], [undecorated (emptyFnDef 36 39 43 "f")]⟩⟩,
      [rootedTypeMember, undecorated (.function (emptyFnDef 36 39 43 "f"))]⟩, tailMacro 48) := by cbv

example : rootedOrdered "impl Tr for crate::S { type A = u8; } tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 37⟩, ⟨0, 4⟩, some ⟨typeAt 5 7 "Tr", ⟨8, 11⟩⟩, crateSelfTy 12,
      ⟨⟨21, 22⟩, ⟨36, 37⟩, [], []⟩⟩, [rootedTypeMember]⟩, tailMacro 38) := by cbv

example : rootedOrdered "impl self::super::m::Tr for super::super::S {} tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 46⟩, ⟨0, 4⟩,
      some ⟨.sourcePath ⟨⟨5, 23⟩, none, pathKw 5 9 .self,
        [⟨⟨9, 11⟩, pathKw 11 16 .super⟩, ⟨⟨16, 18⟩, pathId 18 19 "m"⟩, ⟨⟨19, 21⟩, pathId 21 23 "Tr"⟩]⟩,
        ⟨24, 27⟩⟩,
      .sourcePath ⟨⟨28, 43⟩, none, pathKw 28 33 .super,
        [⟨⟨33, 35⟩, pathKw 35 40 .super⟩, ⟨⟨40, 42⟩, pathId 42 43 "S"⟩]⟩,
      ⟨⟨44, 45⟩, ⟨45, 46⟩, [], []⟩⟩, []⟩, tailMacro 47) := by cbv

private def rootedIssue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match rootedOrdered source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | _ => none

example : rootedIssue "impl crate::Tr for {} tail!{}" =
    some (.parse, .expected, ⟨19, 21⟩, "expected identifier") := by cbv
example : rootedIssue "impl crate::S where S {} tail!{}" =
    some (.parse, .expected, ⟨22, 24⟩, "expected :") := by cbv
example : rootedIssue "impl crate::Tr for crate::S { type A = } tail!{}" =
    some (.parse, .expected, ⟨39, 39⟩, "expected identifier") := by cbv
example : rootedIssue "impl crate::S { type A = u8; }" =
    some (.parse, .unsupported, ⟨16, 20⟩, "inherent associated types are outside this fragment") := by cbv

example : ["impl ::crate::S {}", "impl ::super::S {}", "impl ::Self {}", "impl self::super {}",
    "impl crate {}", "impl Self for S {}", "impl m::crate::S {}", "impl m::self::S {}", "impl m::super::S {}",
    "impl m::Self {}", "impl crate::super::S {}", "impl super::self::S {}", "impl $crate::S {}",
    "impl crate:: {}", "impl crate::T for &S {}", "impl crate::T for <S as A>::B {}", "impl &S for crate::T {}",
    "impl !crate::T for S {}", "unsafe impl crate::T for S {}", "mod m { impl crate::S {} }"].all
    (fun source => (rootedIssue source).isSome) = true := by cbv

example : ["impl ::S {}", "impl crate::S {}", "impl ::pkg::Tr for S {}", "impl Tr for crate::S {}"].all
    (fun source => !(itemPrefix source).isOk && !(orderedPrefix source).isOk && !(parseItemFile source).isOk) = true := by cbv
example : (parseItemFile "mod m { impl self::S {} }").isOk = false := by cbv

-- These were already admitted. The opted-in parser selects the same branch.
example : rootedOrdered "impl crate::S<u8> {}" = orderedPrefix "impl crate::S<u8> {}" := by cbv
example : rootedOrdered "impl crate::T for self::S where {}" = orderedPrefix "impl crate::T for self::S where {}" := by cbv
example : rootedOrdered "impl<T> ::pkg::S<T> {}" = orderedPrefix "impl<T> ::pkg::S<T> {}" := by cbv

private def rootedLong : String := "impl ::A::A::A::A::A::A::A::A::A::A::A::A::A::A::A::A::A::A::A::Z {}"
private def longImplWithEOF (eof : Option Nat) : Except Diagnostic (Grammar.ImplHeadKind × AssociatedItemMode) := do
  let stream ← tokenize rootedLong
  let (head, _) ← Grammar.parseRootedImplHeadPrefix (eof.getD stream.eofByte) stream.trees.tail
  return (head.kind, head.mode)

example : longImplWithEOF none = .ok (.plain, .inherentImpl) := by cbv
example : (longImplWithEOF (some 0)).mapError (fun d => (d.code, d.message)) =
    .error (.unsupported, "parser recursion budget exhausted") := by cbv

private theorem dropLifetimeQuote (s : String) : (s.drop 1).toString = String.ofList (s.toList.drop 1) := by
  apply String.toList_injective
  rw [String.toList_ofList]
  exact String.toList_copy_drop

attribute [local cbv_eval] dropLifetimeQuote

private def referenceOrdered (source : String) : Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseReferenceOrderedAssociatedItemPrefix stream.eofByte stream.trees

private def referenceMixedBody : OrderedAssociatedBody :=
  ⟨⟨20, 21⟩, ⟨67, 68⟩, [],
    [undecorated (.typeItem ⟨⟨22, 34⟩, ⟨22, 26⟩, identAt 27 28 "A",
      .definition ⟨29, 30⟩ (typeAt 31 33 "u8") ⟨33, 34⟩⟩),
     undecorated (.function (emptyFnDef 35 38 42 "f")),
     undecorated (macroAt "m" 45 48 .brace [] none),
     undecorated (constAt "N" 50 ⟨65, 66⟩ (.initialized ⟨62, 63⟩ (.natLit ⟨64, 65⟩ "1") ⟨65, 66⟩))]⟩

example : referenceOrdered "#[a] impl Tr for &S { type A = u8; fn f() {} m!{} const N: u8 = 1; } tail!{}" =
    .ok (⟨⟨[bareAttr 0 "a"], none⟩, ⟨.implItem ⟨⟨5, 68⟩, ⟨5, 9⟩, some ⟨typeAt 10 12 "Tr", ⟨13, 16⟩⟩,
      .ref ⟨17, 19⟩ none .immutable (typeAt 18 19 "S"), referenceMixedBody.functionsOnly⟩,
      referenceMixedBody.members⟩⟩, tailMacro 69) := by cbv

private def nestedRefSelf : Ty :=
  .ref ⟨19, 41⟩ (some ⟨⟨20, 27⟩, "static"⟩) .mutable (.ref ⟨32, 41⟩ none .immutable (crateSelfTy 33))

example : Grammar.ReferencePlainSelf (some ⟨typeAt 5 7 "Tr", ⟨8, 11⟩⟩) nestedRefSelf := by
  exact .reference (.path (.inr ⟨.cratePath .last, rfl, by simp [pathId]⟩))

example : referenceOrdered "impl crate::Tr for &'static mut &crate::S {} tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 44⟩, ⟨0, 4⟩,
      some ⟨.sourcePath ⟨⟨5, 14⟩, none, pathKw 5 10 .crate, [⟨⟨10, 12⟩, pathId 12 14 "Tr"⟩]⟩, ⟨15, 18⟩⟩,
      nestedRefSelf, ⟨⟨42, 43⟩, ⟨43, 44⟩, [], []⟩⟩, []⟩, tailMacro 45) := by cbv

example : referenceOrdered "impl Tr for &'_ S {} tail!{}" =
    .ok (undecorated ⟨.implItem ⟨⟨0, 20⟩, ⟨0, 4⟩, some ⟨typeAt 5 7 "Tr", ⟨8, 11⟩⟩,
      .ref ⟨12, 17⟩ (some ⟨⟨13, 15⟩, "_"⟩) .immutable (typeAt 16 17 "S"),
      ⟨⟨18, 19⟩, ⟨19, 20⟩, [], []⟩⟩, []⟩, tailMacro 21) := by cbv

private def refBodyTrees : List TokenTree := .group .brace ⟨15, 16⟩ ⟨16, 17⟩ [] :: tailMacro 18
private def refSelfTrees : List TokenTree :=
  .leaf ⟨12, 13⟩ (.punct '&' .alone) :: .leaf ⟨13, 14⟩ (.word "S") :: refBodyTrees
private def refInputTrees : List TokenTree :=
  .leaf ⟨5, 7⟩ (.word "Tr") :: .leaf ⟨8, 11⟩ (.word "for") :: refSelfTrees
private def expectedRefHead : Grammar.ImplHead :=
  ⟨none, refInputTrees, some ⟨typeAt 5 7 "Tr", ⟨8, 11⟩⟩,
    .ref ⟨12, 14⟩ none .immutable (typeAt 13 14 "S"), refSelfTrees, none, .plain⟩

example : Grammar.parseReferenceImplHeadPrefix 25 refInputTrees = .ok (expectedRefHead, refBodyTrees) ∧
    expectedRefHead.mode = .traitImpl := by constructor <;> cbv

private def referenceIssue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match referenceOrdered source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | _ => none

example : referenceIssue "impl Tr for & {} tail!{}" =
    some (.parse, .expected, ⟨14, 16⟩, "expected identifier") := by cbv
example : referenceIssue "impl Tr for &S where S {} tail!{}" =
    some (.parse, .expected, ⟨23, 25⟩, "expected :") := by cbv
example : referenceIssue "impl Tr for &S { type A = } tail!{}" =
    some (.parse, .expected, ⟨26, 26⟩, "expected identifier") := by cbv

example : ["impl Tr for &mut S {}", "impl Tr for &'static S {}", "impl Tr for &'static mut S {}",
    "impl Tr for &&S {}", "impl Tr for &crate::S {}", "impl Tr for &'a S {}"].all
    (fun s => (referenceOrdered s).isOk) = true := by cbv

example : ["impl &Tr for S {}", "impl &S {}", "impl Tr for &[S] {}", "impl Tr for &(S) {}",
    "impl Tr for &S<u8> {}", "impl Tr for &<S as A>::B {}", "impl Tr for <S as A>::B {}",
    "impl Tr for &S where {}", "impl<'a> Tr for &'a S {}", "impl Tr<u8> for &S {}", "impl !Tr for &S {}"].all
    (fun s => (referenceIssue s).isSome) = true := by cbv

example : ["impl Tr for &S {}", "impl crate::Tr for &'static mut &crate::S {}"].all
    (fun s => !(itemPrefix s).isOk && !(orderedPrefix s).isOk && !(rootedOrdered s).isOk && !(parseItemFile s).isOk) = true := by cbv
example : (parseItemFile "mod m { impl Tr for &S {} }").isOk = false := by cbv
example : referenceOrdered "impl crate::Tr for self::S where {}" = rootedOrdered "impl crate::Tr for self::S where {}" := by cbv

private def referenceFuel (eof : Option Nat) : Except (ErrorCode × String) (Grammar.ImplHeadKind × AssociatedItemMode) := do
  let stream ← (tokenize "impl Tr for &&&&&&&&&&&&&&&&&&&&S {}").mapError (fun d => (d.code, d.message))
  let (head, _) ← (Grammar.parseReferenceImplHeadPrefix (eof.getD stream.eofByte) stream.trees.tail).mapError
    (fun d => (d.code, d.message))
  return (head.kind, head.mode)

example : referenceFuel none = .ok (.plain, .traitImpl) := by cbv
example : referenceFuel (some 0) = .error (.unsupported, "parser recursion budget exhausted") := by cbv

#print axioms Grammar.parseReferenceImplHeadPrefix_iff
#print axioms Grammar.referenceImplHead_of_rooted
#print axioms Grammar.referenceImplHead_new_shape
#print axioms Grammar.referenceOrderedImpl_plain
#print axioms Grammar.referenceImplHead_for_commit
#print axioms Grammar.referenceImplHead_where_commit
#print axioms Grammar.parseRootedImplHeadPrefix_iff
#print axioms Grammar.rootedImplHead_of_legacy
#print axioms Grammar.legacyImplHead_of_rooted_nonplain
#print axioms Grammar.rootedOrderedImpl_plain
#print axioms Grammar.rootedImplHead_for_commit
#print axioms Grammar.rootedImplHead_where_commit
#print axioms Grammar.parseImplHeadPrefix_iff
#print axioms Grammar.parseTraitHeadPrefix_iff
#print axioms Grammar.implHead_for_commit
#print axioms Grammar.implHead_where_commit
#print axioms Grammar.traitHead_where_commit
#print axioms Grammar.parseAssociatedMemberPrefix_iff
#print axioms Grammar.parseOrderedAssociatedBodyPrefix_iff

end Silmaril.Languages.Rust.Frontend
