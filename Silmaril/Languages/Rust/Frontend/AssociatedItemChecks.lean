module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Frontend.Defs
import Silmaril.Languages.Rust.Grammar.AssociatedItem.Thms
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

#print axioms Grammar.parseAssociatedMemberPrefix_iff
#print axioms Grammar.parseOrderedAssociatedBodyPrefix_iff

end Silmaril.Languages.Rust.Frontend
