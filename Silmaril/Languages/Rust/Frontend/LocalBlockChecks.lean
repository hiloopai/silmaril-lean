module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.LocalBlocks
import all Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Frontend.LocalBlocks
meta import Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

private def macroAt (start stop : Nat) (name : String) (bang opening closing : Span)
    (delim : Delimiter) (trees : List TokenTree) (semi : Option Span) : LocalBlockEntry :=
  .macroStatement ⟨[], ⟨⟨start, closing.endByte⟩, ⟨⟨start, stop⟩, none, ⟨⟨start, stop⟩, name⟩, []⟩,
    bang, ⟨delim, opening, closing, trees⟩⟩, semi⟩

private def mixed : LocalBlock :=
  ⟨⟨0, 1⟩, ⟨61, 62⟩, [
    .legacy (.letBind ⟨2, 12⟩ ⟨⟨6, 7⟩, ⟨⟨6, 7⟩, "x", false⟩, .immutable⟩ none (.natLit ⟨10, 11⟩ "1")),
    .declaration ⟨⟨[⟨⟨13, 17⟩, ⟨13, 14⟩, .outer, ⟨14, 15⟩, ⟨16, 17⟩, none,
      ⟨⟨15, 16⟩, none, ⟨⟨15, 16⟩, "a"⟩, []⟩, .bare⟩], some (.pub ⟨18, 21⟩)⟩,
      .structItem ⟨⟨22, 31⟩, ⟨22, 28⟩, ⟨⟨29, 30⟩, "S", false⟩, .unit ⟨30, 31⟩⟩⟩,
    macroAt 32 33 "m" ⟨33, 34⟩ ⟨34, 35⟩ ⟨35, 36⟩ .paren [] (some ⟨36, 37⟩),
    macroAt 38 39 "m" ⟨39, 40⟩ ⟨40, 41⟩ ⟨42, 43⟩ .bracket [.leaf ⟨41, 42⟩ (.word "z")] (some ⟨43, 44⟩),
    macroAt 45 46 "m" ⟨46, 47⟩ ⟨47, 48⟩ ⟨48, 49⟩ .brace [] (some ⟨49, 50⟩),
    macroAt 51 55 "r#fn" ⟨55, 56⟩ ⟨56, 57⟩ ⟨57, 58⟩ .brace [] none],
    some (.path ⟨59, 60⟩ ⟨⟨59, 60⟩, "x", false⟩ [])⟩

example : parseSelectedLocalBlock "{ let x = 1; #[a] pub struct S; m!(); m![z]; m!{}; r#fn!{} x }" = .ok mixed := by cbv

example : mixed.projectLegacy = none := by cbv

private def issue (source : String) : Option (ErrorCode × Span × String) :=
  match parseSelectedLocalBlock source with
  | .error d => some (d.code, d.span, d.message)
  | .ok _ => none

example : issue "{ m! }" = some (.expected, ⟨5, 5⟩, "expected macro invocation delimiter group") := by cbv
example : issue "{ m!; let x = 1; x }" =
    some (.expected, ⟨4, 5⟩, "expected macro invocation delimiter group") := by cbv

#guard (issue "{ struct ; let y = (); y }").any (fun (code, sp, _) => code == .expected && sp == ⟨9, 10⟩)
#guard (issue "{ m!() }").any (fun (code, sp, _) => code == .unsupported && sp == ⟨7, 7⟩)
#guard (issue "{ m![] () }").isSome
#guard (issue "{ m!{}? }").isSome
#guard (issue "{ m!{}.field }").isSome
#guard (issue "{ pub m!{} }").isSome
#guard (issue "{ mod q {} }").isSome
#guard (issue "{ fn g() { struct S; } }").isSome
#guard (issue "{ extern \"C\" fn f() {} }").isSome
#guard (issue "{ #![allow(unused)] }").isSome

private def unitGroup : TokenTree := .group .brace ⟨0, 1⟩ ⟨2, 3⟩ [.leaf ⟨1, 2⟩ (.punct ';' .alone)]
private def sibling : TokenTree := .leaf ⟨4, 5⟩ (.word "x")

example : Grammar.parseSelectedLocalBlockPrefixWithFuel 3 5 [unitGroup, sibling] =
    .ok (⟨⟨0, 1⟩, ⟨2, 3⟩, [.legacy (.empty ⟨1, 2⟩)], none⟩, [sibling]) := by cbv

example : Grammar.parseSelectedLocalBlockPrefixWithFuel 2 5 [unitGroup, sibling] =
    .error ⟨.parse, .unsupported, ⟨2, 2⟩, none, "parser recursion budget exhausted"⟩ := by cbv

private def legacyOnly : String := "{ #[a] unsafe extern \"C\" { fn g(); } ; let x = (); { (); () }; x }"

private def compareLegacy (source : String) : Prop :=
  (do let b ← parseSelectedLocalBlock source; pure b.projectLegacy) = (do
    let grouped ← group (← lex source)
    let (b, _) ← Grammar.Parser.blockPrefixWithFuel (8 * grouped.eofByte + 16) grouped.eofByte grouped.trees
    pure (some b))

example : compareLegacy legacyOnly := by cbv

#guard match parseSelectedLocalBlock "{ #[a] m!{}; fn g() { (); () } enum E { A } use a::b; () }" with
  | .ok ⟨_, _, [.macroStatement ⟨[a], _, some semi⟩, .declaration ⟨_, .function g⟩,
    .declaration ⟨_, .enumItem _⟩, .declaration ⟨_, .useItem _⟩], some (.unit _)⟩ =>
    a.span == ⟨2, 6⟩ && semi == ⟨11, 12⟩ && g.body.span == ⟨20, 30⟩
  | _ => false

#guard match parseSelectedLocalBlock "{ #[a] unsafe extern \"C\" { fn g(); } struct S; m!{} () }" with
  | .ok ⟨_, _, [.legacy (.externBlock [a] e), .declaration ⟨_, .structItem s⟩,
    .macroStatement m], some (.unit tail)⟩ =>
    match e.abi, e.members with
    | some abi, [.declaration f] =>
      a.span == ⟨2, 6⟩ && e.span == ⟨7, 36⟩ && abi.spelling == "\"C\"" && abi.span == ⟨21, 24⟩ &&
      f.span == ⟨27, 34⟩ && s.span == ⟨37, 46⟩ && m.span == ⟨47, 51⟩ && tail == ⟨52, 54⟩
    | _, _ => false
  | _ => false

end Silmaril.Languages.Rust.Frontend
