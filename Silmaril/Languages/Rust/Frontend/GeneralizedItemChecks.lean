module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.GeneralizedItems
import all Silmaril.Languages.Rust.Frontend.Items
import Silmaril.Languages.Rust.Grammar.GeneralizedItem.Thms
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

private def mixedSource :=
  "#![a] #[b] struct S; trait Tr { type T; fn f(); } #[c] pub mod m { #![d] struct U; " ++
  "#[e] impl crate::Tr for &U { type T = U; fn f() {} } mod n { #![g] use crate::S; " ++
  "trait K { const N: S; } struct V; } mod q; } impl Tr for &S { type T = S; fn f() {} } struct W;  "

private def attr (start : Nat) (name : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨⟨bracket + 1, bracket + 2⟩, none, ⟨⟨bracket + 1, bracket + 2⟩, name⟩, []⟩, .bare⟩

private def identAt (a b : Nat) (text : String) : Ident := ⟨⟨a, b⟩, text, false⟩
private def typeAt (a b : Nat) (text : String) : Ty := .path ⟨a, b⟩ (identAt a b text) []
private def und {α : Type} (a : α) : Decorated α := ⟨⟨[], none⟩, a⟩

private def structAt (start name : Nat) (text : String) : GeneralizedItem :=
  .ordinary (.structItem ⟨⟨start, name + 2⟩, ⟨start, start + 6⟩, identAt name (name + 1) text,
    .unit ⟨name + 1, name + 2⟩⟩)

private def fnHead (start name : Nat) : AssociatedFnHeader :=
  ⟨⟨start, start + 2⟩, identAt name (name + 1) "f", ⟨name + 1, name + 2⟩, ⟨name + 2, name + 3⟩, [], none⟩

private def fnDef (start name openBrace : Nat) : AssociatedFn :=
  ⟨⟨start, openBrace + 2⟩, fnHead start name, .definition ⟨openBrace, openBrace + 1⟩
    ⟨openBrace + 1, openBrace + 2⟩ ⟨⟨openBrace, openBrace + 2⟩, [], none⟩⟩

private def expectedTr : GeneralizedItem :=
  let f : AssociatedFn := ⟨⟨40, 47⟩, fnHead 40 43, .declaration ⟨46, 47⟩⟩
  .associated ⟨.traitItem ⟨⟨21, 49⟩, ⟨21, 26⟩, identAt 27 29 "Tr", ⟨⟨30, 31⟩, ⟨48, 49⟩, [], [und f]⟩⟩,
    [und (.typeItem ⟨⟨32, 39⟩, ⟨32, 36⟩, identAt 37 38 "T", .required ⟨38, 39⟩⟩), und (.function f)]⟩

private def expectedImpl (start : Nat) (tr : Ty) (forByte amp openBrace : Nat) (target : String)
    (typeByte fnByte fnName fnBrace closeBrace : Nat) : GeneralizedItem :=
  let f := fnDef fnByte fnName fnBrace
  .associated ⟨.implItem ⟨⟨start, closeBrace + 1⟩, ⟨start, start + 4⟩, some ⟨tr, ⟨forByte, forByte + 3⟩⟩,
    .ref ⟨amp, amp + 2⟩ none .immutable (typeAt (amp + 1) (amp + 2) target),
    ⟨⟨openBrace, openBrace + 1⟩, ⟨closeBrace, closeBrace + 1⟩, [], [und f]⟩⟩,
    [und (.typeItem ⟨⟨typeByte, typeByte + 11⟩, ⟨typeByte, typeByte + 4⟩, identAt (typeByte + 5) (typeByte + 6) "T",
      .definition ⟨typeByte + 7, typeByte + 8⟩ (typeAt (typeByte + 9) (typeByte + 10) target) ⟨typeByte + 10, typeByte + 11⟩⟩),
     und (.function f)]⟩

private def expectedN : GeneralizedItem :=
  .moduleItem ⟨⟨136, 199⟩, ⟨136, 139⟩, identAt 140 141 "n", .inline ⟨142, 143⟩ ⟨198, 199⟩ [attr 144 "g" true]
    [und (.ordinary (.useItem ⟨⟨150, 163⟩, ⟨150, 153⟩,
      ⟨⟨154, 162⟩, none, ⟨⟨154, 159⟩, "crate"⟩, [⟨⟨159, 161⟩, ⟨⟨161, 162⟩, "S"⟩⟩]⟩, none, ⟨162, 163⟩⟩)),
     und (.associated ⟨.traitItem ⟨⟨164, 187⟩, ⟨164, 169⟩, identAt 170 171 "K", ⟨⟨172, 173⟩, ⟨186, 187⟩, [], []⟩⟩,
       [und (.constItem ⟨⟨174, 185⟩, ⟨174, 179⟩, identAt 180 181 "N", ⟨181, 182⟩, typeAt 183 184 "S",
         .required ⟨184, 185⟩⟩)]⟩), und (structAt 188 195 "V")]⟩

private def expectedM : GeneralizedItem :=
  let rooted : Ty := .sourcePath ⟨⟨93, 102⟩, none, ⟨.keyword ⟨93, 98⟩ .crate, none⟩,
    [⟨⟨98, 100⟩, ⟨.ident (identAt 100 102 "Tr"), none⟩⟩]⟩
  .moduleItem ⟨⟨59, 208⟩, ⟨59, 62⟩, identAt 63 64 "m", .inline ⟨65, 66⟩ ⟨207, 208⟩ [attr 67 "d" true]
    [und (structAt 73 80 "U"), ⟨⟨[attr 83 "e"], none⟩, expectedImpl 88 rooted 103 107 110 "U" 112 124 127 131 134⟩,
     und expectedN, und (.moduleItem ⟨⟨200, 206⟩, ⟨200, 203⟩, identAt 204 205 "q", .declaration ⟨205, 206⟩⟩)]⟩

private def expectedFile : GeneralizedItemFile :=
  ⟨⟨0, 261⟩, [attr 0 "a" true],
    [⟨⟨[attr 6 "b"], none⟩, structAt 11 18 "S"⟩, und expectedTr,
     ⟨⟨[attr 50 "c"], some (.pub ⟨55, 58⟩)⟩, expectedM⟩,
     und (expectedImpl 209 (typeAt 214 216 "Tr") 217 221 224 "S" 226 238 241 245 248), und (structAt 250 257 "W")]⟩

example : parseGeneralizedItemFile mixedSource = .ok expectedFile := by cbv
example : Grammar.projectLegacyItemFile expectedFile = none := by cbv
example : Grammar.projectLegacyItem expectedM = none := by cbv
example : (parseItemFile mixedSource).isOk = false := by cbv

private def legacySource :=
  "#![a] #[b] struct S; trait T { #[a] fn f(); } mod m { #![c] enum E { A } " ++
  "mod n { use crate::S; impl S { fn g() {} } } mod q; } fn h() {}  "

private def selectedProjection (source : String) : Except Diagnostic (Option ItemFile) :=
  (parseGeneralizedItemFile source).map Grammar.projectLegacyItemFile

example : selectedProjection legacySource = (parseItemFile legacySource).map some := by cbv
example : (selectedProjection legacySource).isOk = true := by cbv
example : selectedProjection "mod a { mod b { impl Tr for &S {} } }" = .ok none := by cbv
example : selectedProjection "mod a { mod b { impl crate::S {} } }" = .ok none := by cbv
example : selectedProjection "mod a { mod b { trait Tr { m!(); } } }" = .ok none := by cbv
example : selectedProjection "mod a { mod b { trait Tr { const N: u8; } } }" = .ok none := by cbv

private def selectedPrefix (fuel : Nat) (source : String) : Except Diagnostic (Decorated GeneralizedItem × List TokenTree) := do
  let stream ← group (← lex source)
  Grammar.parseGeneralizedItemPrefixWithFuel fuel stream.eofByte stream.trees

example : selectedPrefix 3 "mod a { mod b { struct S; } } fn z() {}" = .ok
    (und (.moduleItem ⟨⟨0, 29⟩, ⟨0, 3⟩, identAt 4 5 "a", .inline ⟨6, 7⟩ ⟨28, 29⟩ []
      [und (.moduleItem ⟨⟨8, 27⟩, ⟨8, 11⟩, identAt 12 13 "b", .inline ⟨14, 15⟩ ⟨26, 27⟩ []
        [und (structAt 16 23 "S")]⟩)]⟩),
      [.leaf ⟨30, 32⟩ (.word "fn"), .leaf ⟨33, 34⟩ (.word "z"), .group .paren ⟨34, 35⟩ ⟨35, 36⟩ [],
       .group .brace ⟨37, 38⟩ ⟨38, 39⟩ []]) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span × String) :=
  match result with | .error d => some (d.phase, d.code, d.span, d.message) | .ok _ => none

example : issue (selectedPrefix 2 "mod a { mod b { struct S; } } fn z() {}") =
    some (.parse, .unsupported, ⟨16, 22⟩, "parser recursion budget exhausted") := by cbv
example : issue (parseGeneralizedItemFile "mod a { mod b { struct S } } fn z() {}") =
    some (.parse, .expected, ⟨25, 25⟩, "expected struct field braces, parentheses or ;") := by cbv
example : issue (parseGeneralizedItemFile "mod a { impl Tr for &S { type A = } fn z() {} }") =
    some (.parse, .expected, ⟨34, 34⟩, "expected identifier") := by cbv
example : issue (parseGeneralizedItemFile "mod!{} struct S;") =
    some (.parse, .expected, ⟨3, 4⟩, "expected identifier") := by cbv
example : (parseGeneralizedItemFile "r#mod!{} struct S;").isOk = true := by cbv
example : (parseGeneralizedItemFile "mod a { struct S; #![a] }").isOk = false := by cbv
example : (parseGeneralizedItemFile "struct S; @").isOk = false := by cbv

-- E0658 forms are open rubric cases, not selected syntax.
example : ["unsafe extern \"C\" { type Opaque; }", "pub auto trait Marker {}", "pub trait Alias = Copy;",
    "struct S; impl !Send for S {}", "trait T { type A = u8; }", "struct S; impl S { type A = u8; }"].all
    (fun source => !(parseGeneralizedItemFile source).isOk) = true := by cbv

#print axioms Grammar.parseGeneralizedItemPrefixWithFuel_iff
#print axioms Grammar.parseGeneralizedItemFileTrees_iff
#print axioms Grammar.generalizedItem_of_legacy
#print axioms Grammar.generalizedFile_of_legacy

end Silmaril.Languages.Rust.Frontend
