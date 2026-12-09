module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.GeneralizedItems
import all Silmaril.Languages.Rust.Frontend.Items
import Silmaril.Languages.Rust.Grammar.GeneralizedItem.Thms
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

private def und {α : Type} (item : α) : Decorated α := ⟨⟨[], none⟩, item⟩
private def idAt (a b : Nat) (name : String) : Ident := ⟨⟨a, b⟩, name, false⟩
private def structAt (a n : Nat) (name : String) : Decorated GeneralizedItem :=
  und (.ordinary (.structItem ⟨⟨a, n+2⟩, ⟨a, a+6⟩, idAt n (n+1) name, .unit ⟨n+1, n+2⟩⟩))

private def mixed :=
  "type A=(); mod m { struct S; mod n { #[a] pub type r#type=&u8; } trait T { type B; } } struct Z;  "

private def plain : FreeTypeAlias := ⟨⟨0,4⟩, idAt 5 6 "A", ⟨6,7⟩, .unit ⟨7,9⟩, ⟨9,10⟩⟩
private def nested : FreeTypeAlias :=
  ⟨⟨46,50⟩, ⟨⟨51,57⟩, "type", true⟩, ⟨57,58⟩, .ref ⟨58,61⟩ none .immutable (.path ⟨59,61⟩ (idAt 59 61 "u8") []), ⟨61,62⟩⟩
private def attr : Attribute :=
  ⟨⟨37,41⟩, ⟨37,38⟩, .outer, ⟨38,39⟩, ⟨40,41⟩, none, ⟨⟨39,40⟩, none, ⟨⟨39,40⟩, "a"⟩, []⟩, .bare⟩
private def inner : GeneralizedItem :=
  .moduleItem ⟨⟨29,64⟩, ⟨29,32⟩, idAt 33 34 "n", .inline ⟨35,36⟩ ⟨63,64⟩ []
    [⟨⟨[attr], some (.pub ⟨42,45⟩)⟩, .freeTypeAlias nested⟩]⟩
private def tr : GeneralizedItem := .associated
  ⟨.traitItem ⟨⟨65,84⟩, ⟨65,70⟩, idAt 71 72 "T", ⟨⟨73,74⟩, ⟨83,84⟩, [], []⟩⟩,
    [und (.typeItem ⟨⟨75,82⟩, ⟨75,79⟩, idAt 80 81 "B", .required ⟨81,82⟩⟩)]⟩
private def outer : GeneralizedItem :=
  .moduleItem ⟨⟨11,86⟩, ⟨11,14⟩, idAt 15 16 "m", .inline ⟨17,18⟩ ⟨85,86⟩ []
    [structAt 19 26 "S", und inner, und tr]⟩

example : parseGeneralizedItemFile mixed = .ok ⟨⟨0,98⟩, [], [und (.freeTypeAlias plain), und outer, structAt 87 94 "Z"]⟩ := by cbv
example : (nested.headerSpan, nested.rhs.span, nested.span) = (⟨46,57⟩, ⟨58,61⟩, ⟨46,62⟩) := by cbv
example : Grammar.projectLegacyItem (.freeTypeAlias plain) = none := by cbv
example : Grammar.projectLegacyItem outer = none := by cbv
example : (parseGeneralizedItemFile "mod m { mod n { type A=(); } }").map Grammar.projectLegacyItemFile = .ok none := by cbv
example : (parseItemFile "mod m { mod n { type A=(); } }").isOk = false := by cbv

private def groupedPrefix (fuel : Nat) (source : String) : Except Diagnostic (Decorated GeneralizedItem × List TokenTree) := do
  let stream ← group (← lex source)
  Grammar.parseGeneralizedItemPrefixWithFuel fuel stream.eofByte stream.trees

example : groupedPrefix 1 "type A=(); S" = .ok (und (.freeTypeAlias plain), [.leaf ⟨11,12⟩ (.word "S")]) := by cbv
example : (groupedPrefix 0 "type A=(); S").isOk = false := by cbv

private def issue (source : String) : Option (String × Span) :=
  match parseGeneralizedItemFile source with
  | .ok _ => none
  | .error d => some (d.message, d.span)

example : issue "mod m {type A=() }" = some ("expected ;", ⟨17,17⟩) := by cbv
example : issue "type A; struct S;" = some ("expected =", ⟨6,7⟩) := by cbv
example : (issue "type A=; struct S;").isSome = true := by cbv
example : (issue "type A==u8;").isSome = true := by cbv
example : (issue "type A<T>=T;").isSome = true := by cbv
example : issue "type A where u8: Copy = u8;" = some ("expected =", ⟨7,12⟩) := by cbv
example : (issue "type A<T = u8> = T;").isSome = true := by cbv
example : issue "type A=u8 where u8: Copy;" = some ("expected ;", ⟨10,15⟩) := by cbv
example : (issue "type!{}").isSome = true := by cbv
example : (parseGeneralizedItemFile "r#type!{}").isOk = true := by cbv

end Silmaril.Languages.Rust.Frontend
