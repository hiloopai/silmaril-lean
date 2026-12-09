module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import Silmaril.Languages.Rust.Grammar.GenericUnion.Thms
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

/-! # Rust 2024 union item regressions -/

namespace Silmaril.Languages.Rust.Frontend

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨⟨bracket + 1, bracket + 2⟩, none, ⟨⟨bracket + 1, bracket + 2⟩, spelling⟩, []⟩, .bare⟩

private def docAttr (span : Span) (spelling : String) : Attribute :=
  ⟨span, span, .outer, span, span, none, ⟨span, none, ⟨span, "doc"⟩, []⟩,
    .equals span [.leaf span (.literal .string spelling)]⟩

private def nestedSource :=
  "mod a { mod b { #![i]\n/// café\n#[u]\npub(super) union r#gen {\n" ++
  "/// field\n#[f] pub(in crate::a) β: &mut T,\nr#type: [u8; 4],\n}\n" ++
  "struct S; } enum E {} }\nunion Empty {} \n"

private def nestedUnion : Decorated Item :=
  ⟨⟨[docAttr ⟨22, 31⟩ "\" café\"", bareAttr 32 "u"],
      some (.restricted ⟨37, 40⟩ ⟨40, 41⟩ .super ⟨41, 46⟩ ⟨46, 47⟩)⟩,
    .unionItem ⟨⟨48, 124⟩, ⟨48, 53⟩, ⟨⟨54, 59⟩, "gen", true⟩, ⟨60, 61⟩, ⟨123, 124⟩,
      [⟨⟨[docAttr ⟨62, 71⟩ "\" field\"", bareAttr 72 "f"],
          some (.restrictedIn ⟨77, 80⟩ ⟨80, 81⟩ ⟨81, 83⟩
            ⟨⟨84, 92⟩, none, ⟨⟨84, 89⟩, "crate"⟩, [⟨⟨89, 91⟩, ⟨⟨91, 92⟩, "a"⟩⟩]⟩ ⟨92, 93⟩)⟩,
        ⟨⟨94, 104⟩, ⟨⟨94, 96⟩, "β", false⟩, ⟨96, 97⟩,
          .ref ⟨98, 104⟩ none .mutable (.path ⟨103, 104⟩ ⟨⟨103, 104⟩, "T", false⟩ []),
          some ⟨104, 105⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨106, 121⟩, ⟨⟨106, 112⟩, "type", true⟩, ⟨112, 113⟩,
          .array ⟨114, 121⟩ ⟨114, 115⟩ (.path ⟨115, 117⟩ ⟨⟨115, 117⟩, "u8", false⟩ [])
            ⟨117, 118⟩ ⟨119, 120⟩ "4" ⟨120, 121⟩, some ⟨121, 122⟩⟩⟩]⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile nestedSource = .ok
    ⟨⟨0, 165⟩, [],
      [⟨⟨[], none⟩, .modItem ⟨⟨0, 148⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "a", false⟩,
          .inline ⟨6, 7⟩ ⟨147, 148⟩ []
            [⟨⟨[], none⟩, .modItem ⟨⟨8, 136⟩, ⟨8, 11⟩, ⟨⟨12, 13⟩, "b", false⟩,
                .inline ⟨14, 15⟩ ⟨135, 136⟩ [bareAttr 16 "i" true]
                  [nestedUnion, ⟨⟨[], none⟩, .structItem
                    ⟨⟨125, 134⟩, ⟨125, 131⟩, ⟨⟨132, 133⟩, "S", false⟩, .unit ⟨133, 134⟩⟩⟩]⟩⟩,
             ⟨⟨[], none⟩, .enumItem
                ⟨⟨137, 146⟩, ⟨137, 141⟩, ⟨⟨142, 143⟩, "E", false⟩, ⟨144, 145⟩, ⟨145, 146⟩, []⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .unionItem
          ⟨⟨149, 163⟩, ⟨149, 154⟩, ⟨⟨155, 160⟩, "Empty", false⟩, ⟨161, 162⟩, ⟨162, 163⟩, []⟩⟩]⟩ := by cbv

example : nestedUnion.value.span = ⟨48, 124⟩ := rfl

example (suffix : List TokenTree) :
    Grammar.parseItemPrefix 40
      (.leaf ⟨0, 5⟩ (.word "union") :: .leaf ⟨6, 7⟩ (.word "U") ::
        .group .brace ⟨8, 9⟩ ⟨9, 10⟩ [] :: suffix) =
      .ok (⟨⟨[], none⟩, .unionItem ⟨⟨0, 10⟩, ⟨0, 5⟩, ⟨⟨6, 7⟩, "U", false⟩,
        ⟨8, 9⟩, ⟨9, 10⟩, []⟩⟩, suffix) := by cbv

#guard match parseItemFile
    "union!{} r#union!(); ::union![]; union::m!{} m::union!{} union union { union: u8 }" with
  | .ok ⟨_, [], [⟨_, .macroItem a⟩, ⟨_, .macroItem b⟩, ⟨_, .macroItem c⟩,
      ⟨_, .macroItem d⟩, ⟨_, .macroItem e⟩, ⟨_, .unionItem u⟩]⟩ =>
    [a, b, c, d, e].map (·.invocation.path.head.spelling) ==
        ["union", "r#union", "union", "union", "m"] &&
      c.invocation.path.leadingColonColon.isSome &&
      d.invocation.path.tail.map (·.segment.spelling) == ["m"] &&
      e.invocation.path.tail.map (·.segment.spelling) == ["union"] &&
      u.name.text == "union" && !u.name.raw &&
      (match u.fields with
       | [field] => field.value.name.text == "union" && field.value.commaSpan.isNone
       | _ => false)
  | _ => false

-- The legacy function parser also continues to admit weak and raw spellings.
example : (parseFile "fn union(r#union: union) {} fn r#union(union: r#union) {}").isOk = true := by cbv
example : (parseFile "fn union() {} union U {}").isOk = false := by cbv

-- Duplicate names and field type restrictions are checked after parsing in rustc.
#guard (parseItemFile "union U { a: String, a: u8 }").isOk

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.message)

example : issue "union  " = some (.parse, .expected, ⟨7, 7⟩, "expected macro invocation bang") := by cbv
example : issue "union {}" = some (.parse, .expected, ⟨6, 8⟩, "expected macro invocation bang") := by cbv
example : issue "union gen {}" = some (.parse, .expected, ⟨6, 9⟩, "expected macro invocation bang") := by cbv
example : issue "union _ {}" = some (.parse, .expected, ⟨6, 7⟩, "expected macro invocation bang") := by cbv
example : issue "r#union U {}" = some (.parse, .expected, ⟨8, 9⟩, "expected macro invocation bang") := by cbv
example : issue "union U  " = some (.parse, .expected, ⟨9, 9⟩, "expected union field braces") := by cbv
example : issue "union U;" = some (.parse, .expected, ⟨7, 8⟩, "expected union field braces") := by cbv
example : issue "union U(u8);" = some (.parse, .expected, ⟨7, 11⟩, "expected union field braces") := by cbv
#guard !(parseItemFile "union U {};").isOk

example : issue "union U<T,,> { f: T }" = some (.parse, .expected, ⟨10, 11⟩, "expected identifier") := by cbv
example : issue "union U<T> where T: Copy;" = some (.parse, .expected, ⟨24, 25⟩, "expected union field braces") := by cbv
example : issue "mod m { union U<> }" = some (.parse, .expected, ⟨18, 18⟩, "expected union field braces") := by cbv
example : issue "union U<> { a: u8 b: u8 }" =
    some (.parse, .expected, ⟨18, 19⟩, "expected , or end of union fields") := by cbv
example : issue "union U<> { #![a] f: u8 }" =
    some (.parse, .unsupported, ⟨12, 17⟩, "expected an outer attribute") := by cbv

example : ["union U where T: Copy<T: Copy> { f: T }", "union U<T = u8> { f: T }",
    "union U<T: Copy>(T);", "union<T> { f: T }", "r#union U<T: Copy> { f: T }",
    "fn f() { union U<T: Copy> { f: T } }"].all
    (fun source => !(parseItemFile source).isOk) = true := by cbv
example : (parseFile "union U<T: Copy> { f: T }").isOk = false := by cbv
-- Parse-only: the field may still fail Rust validation (E0740).
example : (parseItemFile "union U<T> { f: T }").isOk = true := by cbv
example : issue "union U { , }" = some (.parse, .expected, ⟨10, 11⟩, "expected identifier") := by cbv
example : issue "union U { a: u8,, }" = some (.parse, .expected, ⟨16, 17⟩, "expected identifier") := by cbv
example : issue "union U { a: u8 b: u8 }" =
    some (.parse, .expected, ⟨16, 17⟩, "expected , or end of union fields") := by cbv
example : issue "union U { #![a] x: u8 }" =
    some (.parse, .unsupported, ⟨10, 15⟩, "expected an outer attribute") := by cbv
#guard !(parseItemFile "union U { pub(in) x: u8 }").isOk

private def identAt (a b : Nat) (text : String) : Ident := ⟨⟨a, b⟩, text, false⟩

private def typeAt (a b : Nat) (text : String) : Ty := .path ⟨a, b⟩ (identAt a b text) []

private def copyBounds (colon : Nat) : BoundsClause GenericBound :=
  let a := colon + 2
  let b := colon + 6
  ⟨⟨colon, b⟩, ⟨colon, colon + 1⟩,
    [⟨.trait ⟨⟨a, b⟩, none, none,
        ⟨⟨⟨a, b⟩, none, ⟨.ident (identAt a b "Copy"), none⟩, []⟩,
          [.leaf ⟨a, b⟩ (.word "Copy")]⟩⟩, none⟩]⟩

private def copyPredicate (a colon : Nat) (text : String) (comma : Option Span) :
    GenericListEntry WherePredicate :=
  ⟨.type ⟨a, colon + 6⟩ ⟨typeAt a colon text, [.leaf ⟨a, colon⟩ (.word text)]⟩ (copyBounds colon), comma⟩

private def bothUnion : Decorated Item :=
  ⟨⟨[bareAttr 0 "u"], some (.pub ⟨5, 8⟩)⟩, .genericUnionItem
    ⟨⟨9, 90⟩, ⟨9, 14⟩, identAt 15 16 "U",
      some ⟨⟨16, 41⟩, ⟨16, 17⟩,
        [⟨.type ⟨17, 24⟩ (identAt 17 18 "T") (some (copyBounds 18)), some ⟨24, 25⟩⟩,
         ⟨.const ⟨25, 39⟩ ⟨25, 30⟩ (identAt 31 32 "N") ⟨32, 33⟩
            ⟨typeAt 34 39 "usize", [.leaf ⟨34, 39⟩ (.word "usize")]⟩, some ⟨39, 40⟩⟩], ⟨40, 41⟩⟩,
      some ⟨⟨42, 65⟩, ⟨42, 47⟩, [copyPredicate 48 49 "T" (some ⟨55, 56⟩),
        copyPredicate 56 58 "u8" (some ⟨64, 65⟩)]⟩,
      ⟨66, 67⟩, ⟨89, 90⟩,
      [⟨⟨[bareAttr 68 "f"], some (.pub ⟨73, 76⟩)⟩,
          ⟨⟨77, 81⟩, identAt 77 78 "a", ⟨78, 79⟩, typeAt 80 81 "T", some ⟨81, 82⟩⟩⟩,
        ⟨⟨[], none⟩, ⟨⟨83, 88⟩, identAt 83 84 "b", ⟨84, 85⟩, typeAt 86 88 "u8", none⟩⟩]⟩⟩

private def unionPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : unionPrefix "#[u] pub union U<T: Copy,const N: usize,> where T: Copy,u8: Copy, { #[f] pub a: T, b: u8 } tail!{}" =
    .ok (bothUnion, [.leaf ⟨91, 95⟩ (.word "tail"), .leaf ⟨95, 96⟩ (.punct '!' .alone),
      .group .brace ⟨96, 97⟩ ⟨97, 98⟩ []]) := by cbv
example : bothUnion.value.span = ⟨9, 90⟩ := rfl

example : parseItemFile "union A<T: Copy> { a: T } mod m { union B where u8: Copy { b: u8 } }" =
    .ok ⟨⟨0, 68⟩, [],
      [⟨⟨[], none⟩, .genericUnionItem ⟨⟨0, 25⟩, ⟨0, 5⟩, identAt 6 7 "A",
        some ⟨⟨7, 16⟩, ⟨7, 8⟩,
          [⟨.type ⟨8, 15⟩ (identAt 8 9 "T") (some (copyBounds 9)), none⟩], ⟨15, 16⟩⟩,
        none, ⟨17, 18⟩, ⟨24, 25⟩,
        [⟨⟨[], none⟩, ⟨⟨19, 23⟩, identAt 19 20 "a", ⟨20, 21⟩, typeAt 22 23 "T", none⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨26, 68⟩, ⟨26, 29⟩, identAt 30 31 "m",
         .inline ⟨32, 33⟩ ⟨67, 68⟩ [] [⟨⟨[], none⟩, .genericUnionItem ⟨⟨34, 66⟩, ⟨34, 39⟩,
            identAt 40 41 "B", none, some ⟨⟨42, 56⟩, ⟨42, 47⟩, [copyPredicate 48 50 "u8" none]⟩,
            ⟨57, 58⟩, ⟨65, 66⟩, [⟨⟨[], none⟩,
              ⟨⟨59, 64⟩, identAt 59 60 "b", ⟨60, 61⟩, typeAt 62 64 "u8", none⟩⟩]⟩⟩]⟩⟩]⟩ := by cbv

private def emptyUnionInput (suffix : List TokenTree) : List TokenTree :=
  .leaf ⟨6, 7⟩ (.word "U") :: .leaf ⟨7, 8⟩ (.punct '<' .joint) ::
    .leaf ⟨8, 9⟩ (.punct '>' .alone) :: .group .brace ⟨10, 11⟩ ⟨11, 12⟩ [] :: suffix

private def emptyUnion : Decorated Item := ⟨⟨[], none⟩, .genericUnionItem
  ⟨⟨0, 12⟩, ⟨0, 5⟩, identAt 6 7 "U", some ⟨⟨7, 9⟩, ⟨7, 8⟩, [], ⟨8, 9⟩⟩, none,
    ⟨10, 11⟩, ⟨11, 12⟩, []⟩⟩

example (suffix : List TokenTree) : Grammar.parseItemPrefix 20
    (.leaf ⟨0, 5⟩ (.word "union") :: emptyUnionInput suffix) = .ok (emptyUnion, suffix) := by
  unfold emptyUnion
  apply (Grammar.parseItemPrefix_genericUnion_iff (by rfl)).mpr
  apply Grammar.GenericUnionPrefix.brace (afterName := (emptyUnionInput suffix).drop 1)
    (afterParams := (emptyUnionInput suffix).drop 3) (closing := ⟨11, 12⟩) (children := []) (body := .empty)
  all_goals cbv

example (suffix : List TokenTree) : Grammar.parseDecoratedItem 20 1 []
    (.leaf ⟨0, 5⟩ (.word "union") :: emptyUnionInput suffix) = .ok (emptyUnion, suffix) := by cbv
example : (Grammar.parseDecoratedItem 20 0 []
    (.leaf ⟨0, 5⟩ (.word "union") :: emptyUnionInput [])).mapError (fun d => (d.phase, d.code, d.span)) =
    .error (.parse, .unsupported, ⟨0, 5⟩) := by cbv

#print axioms Grammar.parseItemPrefix_genericUnion_iff

end Silmaril.Languages.Rust.Frontend
