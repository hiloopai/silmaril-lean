module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.Supertrait.Defs
meta import Silmaril.Languages.Rust.Grammar.Supertrait.Defs
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import Silmaril.Languages.Rust.Grammar.Supertrait.Thms
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

private def mixed := "#[x] pub trait T<X>: A+Display where X: B { type Y; const N: u8; fn f(); }"
private def idAt (a b : Nat) (name : String) : Ident := ⟨⟨a,b⟩, name, false⟩
private def leaf (a b : Nat) (name : String) : TokenTree := .leaf ⟨a,b⟩ (.word name)
private def ty (a b : Nat) (name : String) : Ty := .path ⟨a,b⟩ (idAt a b name) []
private def bound (n : Nat) (name : String) : GenericBound :=
  let endByte := n + name.utf8ByteSize
  .trait ⟨⟨n,endByte⟩, none, none, ⟨⟨⟨n,endByte⟩, none, ⟨.ident (idAt n endByte name), none⟩, []⟩,
    [leaf n endByte name]⟩⟩
private def und (i : AssociatedItem) : Decorated AssociatedItem := ⟨⟨[], none⟩, i⟩

private def expected : Decorated SupertraitItem :=
  ⟨⟨[⟨⟨0,4⟩, ⟨0,1⟩, .outer, ⟨1,2⟩, ⟨3,4⟩, none, ⟨⟨2,3⟩, none, ⟨⟨2,3⟩, "x"⟩, []⟩, .bare⟩],
      some (.pub ⟨5,8⟩)⟩,
    ⟨⟨9,14⟩, idAt 15 16 "T", some ⟨⟨16,19⟩, ⟨16,17⟩, [⟨.type ⟨17,18⟩ (idAt 17 18 "X") none, none⟩], ⟨18,19⟩⟩,
      ⟨⟨19,30⟩, ⟨19,20⟩, [⟨bound 21 "A", some ⟨22,23⟩⟩, ⟨bound 23 "Display", none⟩]⟩,
      some ⟨⟨31,41⟩, ⟨31,36⟩, [⟨.type ⟨37,41⟩ ⟨ty 37 38 "X", [leaf 37 38 "X"]⟩
        ⟨⟨38,41⟩, ⟨38,39⟩, [⟨bound 40 "B", none⟩]⟩, none⟩]⟩,
      ⟨⟨42,43⟩, ⟨73,74⟩, [],
        [und (.typeItem ⟨⟨44,51⟩, ⟨44,48⟩, idAt 49 50 "Y", .required ⟨50,51⟩⟩),
         und (.constItem ⟨⟨52,64⟩, ⟨52,57⟩, idAt 58 59 "N", ⟨59,60⟩, ty 61 63 "u8", .required ⟨63,64⟩⟩),
         und (.function ⟨⟨65,72⟩, ⟨⟨65,67⟩, idAt 68 69 "f", ⟨69,70⟩, ⟨70,71⟩, [], none⟩, .declaration ⟨71,72⟩⟩)]⟩⟩⟩

example : parseSupertrait mixed = .ok expected := by cbv
example : expected.value.span = ⟨9,74⟩ := by cbv

private def groupedPrefix (source : String) := do
  let stream ← group (← lex source)
  parseSupertraitPrefix stream.eofByte stream.trees

example : groupedPrefix (mixed ++ " Tail") = .ok (expected, [leaf 75 79 "Tail"]) := by cbv

private def issue (source : String) : Option (String × Span) :=
  match parseSupertrait source with
  | .error d => some (d.message, d.span)
  | .ok _ => none

example : issue (mixed ++ " Tail") = some ("expected end of input", ⟨75,79⟩) := by cbv
example : issue "trait T:A where X: B { type Y } other" = some ("expected ;", ⟨30,30⟩) := by cbv
example : issue "trait T:A" = some ("expected associated item braces", ⟨9,9⟩) := by cbv
example : (issue "trait T:A + +B { fn f(); }").isSome = true := by cbv
example : (issue "trait T::A { fn f(); }").isSome = true := by cbv
example : (issue "trait T:for<'a> A<'a> {}").isSome = true := by cbv
example : (issue "trait T:A { type X<U>; }").isSome = true := by cbv
example : (issue "trait T {}").isSome = true := by cbv
example : (parseSupertrait "trait T: where {} ").isOk = true := by cbv
example : (parseItemFileTrees 14 [leaf 0 5 "trait", leaf 6 7 "T", .leaf ⟨7,8⟩ (.punct ':' .alone),
    leaf 8 9 "A", .group .brace ⟨10,11⟩ ⟨11,12⟩ []]).isOk = false := by cbv

#guard match parseSupertrait "trait T<'a, X: Copy, const N: usize>: A + 'a where X: 'a {}" with
  | .ok ⟨_, value⟩ =>
    value.generics.any (fun params => params.params.length == 3) &&
      match value.supertraits.bounds with
      | [⟨.trait _, some plus⟩, ⟨.lifetime name, none⟩] =>
        plus.startByte + 2 == name.span.startByte && name.text == "a"
      | _ => false
  | _ => false

#print axioms parseSupertraitPrefix_iff
#print axioms parseSupertraitTrees_iff

end Silmaril.Languages.Rust.Grammar
