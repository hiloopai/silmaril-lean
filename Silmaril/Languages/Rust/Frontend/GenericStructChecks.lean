module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import Silmaril.Languages.Rust.Grammar.GenericUnitStruct.Thms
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

/-! # Rust 2024 named and unit struct headers through the shared item frontend -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def identAt (start stop : Nat) (text : String) : Ident :=
  ⟨⟨start, stop⟩, text, false⟩

private def typeAt (start stop : Nat) (text : String) : Ty :=
  .path ⟨start, stop⟩ (identAt start stop text) []

private def traitAt (start stop : Nat) (text : String) : GenericSpelling (SourcePath Ty) :=
  ⟨⟨⟨start, stop⟩, none, ⟨.ident (identAt start stop text), none⟩, []⟩,
    [.leaf ⟨start, stop⟩ (.word text)]⟩

private def bareAttr (start : Nat) (text : String) : Attribute :=
  let nameSpan : Span := ⟨start + 2, start + 3⟩
  ⟨⟨start, start + 4⟩, ⟨start, start + 1⟩, .outer, ⟨start + 1, start + 2⟩,
    ⟨start + 3, start + 4⟩, none, ⟨nameSpan, none, ⟨nameSpan, text⟩, []⟩, .bare⟩

private def decoratedSource :=
  "#[a] pub(crate) struct r#gen<'a:'static,T:(?Tr)+'a,const N:Box<Vec<T>>,> " ++
  "where T:Tr+'a,'a:'static+, { #[f] pub β: Box<T>, }"

private def decoratedParams : GenericParams :=
  ⟨⟨28, 72⟩, ⟨28, 29⟩,
    [⟨.lifetime ⟨29, 39⟩ ⟨⟨29, 31⟩, "a"⟩
        (some ⟨⟨31, 39⟩, ⟨31, 32⟩, [⟨⟨⟨32, 39⟩, "static"⟩, none⟩]⟩), some ⟨39, 40⟩⟩,
     ⟨.type ⟨40, 50⟩ (identAt 40 41 "T") (some ⟨⟨41, 50⟩, ⟨41, 42⟩,
        [⟨.trait ⟨⟨42, 47⟩, some (⟨42, 43⟩, ⟨46, 47⟩), some ⟨43, 44⟩, traitAt 44 46 "Tr"⟩,
            some ⟨47, 48⟩⟩,
         ⟨.lifetime ⟨⟨48, 50⟩, "a"⟩, none⟩]⟩), some ⟨50, 51⟩⟩,
     ⟨.const ⟨51, 70⟩ ⟨51, 56⟩ (identAt 57 58 "N") ⟨58, 59⟩
        ⟨.path ⟨59, 70⟩ (identAt 59 62 "Box")
            [.path ⟨63, 69⟩ (identAt 63 66 "Vec") [typeAt 67 68 "T"]],
          [.leaf ⟨59, 62⟩ (.word "Box"), .leaf ⟨62, 63⟩ (.punct '<' .alone),
           .leaf ⟨63, 66⟩ (.word "Vec"), .leaf ⟨66, 67⟩ (.punct '<' .alone),
           .leaf ⟨67, 68⟩ (.word "T"), .leaf ⟨68, 69⟩ (.punct '>' .joint),
           .leaf ⟨69, 70⟩ (.punct '>' .joint)]⟩, some ⟨70, 71⟩⟩],
    ⟨71, 72⟩⟩

private def decoratedWhere : WhereClause :=
  ⟨⟨73, 99⟩, ⟨73, 78⟩,
    [⟨.type ⟨79, 86⟩ ⟨typeAt 79 80 "T", [.leaf ⟨79, 80⟩ (.word "T")]⟩
        ⟨⟨80, 86⟩, ⟨80, 81⟩,
          [⟨.trait ⟨⟨81, 83⟩, none, none, traitAt 81 83 "Tr"⟩, some ⟨83, 84⟩⟩,
           ⟨.lifetime ⟨⟨84, 86⟩, "a"⟩, none⟩]⟩, some ⟨86, 87⟩⟩,
     ⟨.lifetime ⟨87, 98⟩ ⟨⟨87, 89⟩, "a"⟩
        ⟨⟨89, 98⟩, ⟨89, 90⟩, [⟨⟨⟨90, 97⟩, "static"⟩, some ⟨97, 98⟩⟩]⟩, some ⟨98, 99⟩⟩]⟩

private def decoratedStruct : Decorated Item :=
  ⟨⟨[bareAttr 0 "a"], some (.restricted ⟨5, 8⟩ ⟨8, 9⟩ .crate ⟨9, 14⟩ ⟨14, 15⟩)⟩,
    .genericStructItem ⟨⟨16, 124⟩, ⟨16, 22⟩, ⟨⟨23, 28⟩, "gen", true⟩, some decoratedParams,
      some decoratedWhere, ⟨100, 101⟩, ⟨123, 124⟩,
      [⟨⟨[bareAttr 102 "f"], some (.pub ⟨107, 110⟩)⟩,
        ⟨⟨111, 121⟩, identAt 111 113 "β", ⟨113, 114⟩,
          .path ⟨115, 121⟩ (identAt 115 118 "Box") [typeAt 119 120 "T"], some ⟨121, 122⟩⟩⟩]⟩⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix (decoratedSource ++ " next![];") = .ok
    (decoratedStruct,
      [.leaf ⟨125, 129⟩ (.word "next"), .leaf ⟨129, 130⟩ (.punct '!' .alone),
       .group .bracket ⟨130, 131⟩ ⟨131, 132⟩ [], .leaf ⟨132, 133⟩ (.punct ';' .alone)]) := by cbv

example : decoratedStruct.value.span = ⟨16, 124⟩ := rfl

example : parseItemFile "struct Empty<> {} mod m { struct W where u8: Copy, {} struct Tail; } struct Last {}" =
    .ok ⟨⟨0, 83⟩, [],
      [⟨⟨[], none⟩, .genericStructItem ⟨⟨0, 17⟩, ⟨0, 6⟩, identAt 7 12 "Empty",
        some ⟨⟨12, 14⟩, ⟨12, 13⟩, [], ⟨13, 14⟩⟩, none, ⟨15, 16⟩, ⟨16, 17⟩, []⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨18, 68⟩, ⟨18, 21⟩, identAt 22 23 "m",
        .inline ⟨24, 25⟩ ⟨67, 68⟩ []
          [⟨⟨[], none⟩, .genericStructItem ⟨⟨26, 53⟩, ⟨26, 32⟩, identAt 33 34 "W", none,
            some ⟨⟨35, 50⟩, ⟨35, 40⟩,
              [⟨.type ⟨41, 49⟩ ⟨typeAt 41 43 "u8", [.leaf ⟨41, 43⟩ (.word "u8")]⟩
                  ⟨⟨43, 49⟩, ⟨43, 44⟩, [⟨.trait ⟨⟨45, 49⟩, none, none, traitAt 45 49 "Copy"⟩, none⟩]⟩,
                some ⟨49, 50⟩⟩]⟩, ⟨51, 52⟩, ⟨52, 53⟩, []⟩⟩,
           ⟨⟨[], none⟩, .structItem ⟨⟨54, 66⟩, ⟨54, 60⟩, identAt 61 65 "Tail", .unit ⟨65, 66⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨69, 83⟩, ⟨69, 75⟩, identAt 76 80 "Last", .named ⟨81, 82⟩ ⟨82, 83⟩ []⟩⟩]⟩ :=
  by cbv

example : parseItemFile "struct W where {}" = .ok
    ⟨⟨0, 17⟩, [], [⟨⟨[], none⟩, .genericStructItem ⟨⟨0, 17⟩, ⟨0, 6⟩, identAt 7 8 "W", none,
      some ⟨⟨9, 14⟩, ⟨9, 14⟩, []⟩, ⟨15, 16⟩, ⟨16, 17⟩, []⟩⟩]⟩ := by cbv

example : (parseItemFile "struct Q<T> where Box<<T as Tr>::Assoc>: Tr { f: Box<<T as Tr>::Assoc> }").isOk =
    true := by cbv

example : (parseItemFile "mod m { #[a] pub struct S<'a, T, const N: usize> where T: 'a { f: &'a T } }").isOk =
    true := by cbv

private def constParams (start : Nat) (trailing : Bool) : GenericParams :=
  let close := start + if trailing then 16 else 15
  ⟨⟨start, close + 1⟩, ⟨start, start + 1⟩,
    [⟨.const ⟨start + 1, start + 15⟩ ⟨start + 1, start + 6⟩ (identAt (start + 7) (start + 8) "N")
        ⟨start + 8, start + 9⟩
        ⟨typeAt (start + 10) (start + 15) "usize", [.leaf ⟨start + 10, start + 15⟩ (.word "usize")]⟩,
      if trailing then some ⟨start + 15, close⟩ else none⟩], ⟨close, close + 1⟩⟩

private def copyWhere (start : Nat) (trailing : Bool) : WhereClause :=
  let stop := start + 14
  ⟨⟨start, stop + if trailing then 1 else 0⟩, ⟨start, start + 5⟩,
    [⟨.type ⟨start + 6, stop⟩
        ⟨typeAt (start + 6) (start + 8) "u8", [.leaf ⟨start + 6, start + 8⟩ (.word "u8")]⟩
        ⟨⟨start + 8, stop⟩, ⟨start + 8, start + 9⟩,
          [⟨.trait ⟨⟨start + 10, stop⟩, none, none, traitAt (start + 10) stop "Copy"⟩, none⟩]⟩,
      if trailing then some ⟨stop, stop + 1⟩ else none⟩]⟩

private def bothUnit : Item := .genericUnitStructItem
  ⟨⟨9, 51⟩, ⟨9, 15⟩, identAt 16 17 "U", some (constParams 17 true), some (copyWhere 35 true), ⟨50, 51⟩⟩

example : itemPrefix "#[a] pub struct U<const N: usize,> where u8: Copy,; struct Tail;" =
    .ok (⟨⟨[bareAttr 0 "a"], some (.pub ⟨5, 8⟩)⟩, bothUnit⟩,
      [.leaf ⟨52, 58⟩ (.word "struct"), .leaf ⟨59, 63⟩ (.word "Tail"), .leaf ⟨63, 64⟩ (.punct ';' .alone)]) := by cbv

example : bothUnit.span = ⟨9, 51⟩ := rfl

example : parseItemFile "struct U<const N: usize>;" = .ok ⟨⟨0, 25⟩, [],
    [⟨⟨[], none⟩, .genericUnitStructItem ⟨⟨0, 25⟩, ⟨0, 6⟩, identAt 7 8 "U",
      some (constParams 8 false), none, ⟨24, 25⟩⟩⟩]⟩ := by cbv

example : parseItemFile "mod m { mod n { struct W where u8: Copy; struct T(); } }" =
    .ok ⟨⟨0, 56⟩, [], [⟨⟨[], none⟩, .modItem ⟨⟨0, 56⟩, ⟨0, 3⟩, identAt 4 5 "m",
      .inline ⟨6, 7⟩ ⟨55, 56⟩ [] [⟨⟨[], none⟩, .modItem ⟨⟨8, 54⟩, ⟨8, 11⟩, identAt 12 13 "n",
        .inline ⟨14, 15⟩ ⟨53, 54⟩ []
          [⟨⟨[], none⟩, .genericUnitStructItem ⟨⟨16, 40⟩, ⟨16, 22⟩, identAt 23 24 "W",
            none, some (copyWhere 25 false), ⟨39, 40⟩⟩⟩,
           ⟨⟨[], none⟩, .structItem ⟨⟨41, 52⟩, ⟨41, 47⟩, identAt 48 49 "T",
            .tuple ⟨49, 50⟩ ⟨50, 51⟩ [] ⟨51, 52⟩⟩⟩]⟩⟩]⟩⟩]⟩ := by cbv

private def emptyUnitInput : List TokenTree :=
  [.leaf ⟨7, 8⟩ (.word "E"), .leaf ⟨8, 9⟩ (.punct '<' .joint),
    .leaf ⟨9, 10⟩ (.punct '>' .alone), .leaf ⟨11, 16⟩ (.word "where"),
    .leaf ⟨16, 17⟩ (.punct ';' .alone), .leaf ⟨18, 20⟩ (.word "fn")]

private def emptyUnitTrees : List TokenTree := .leaf ⟨0, 6⟩ (.word "struct") :: emptyUnitInput

private def emptyUnitResult : Decorated Item × List TokenTree :=
  (⟨⟨[], none⟩, .genericUnitStructItem ⟨⟨0, 17⟩, ⟨0, 6⟩, identAt 7 8 "E",
      some ⟨⟨8, 10⟩, ⟨8, 9⟩, [], ⟨9, 10⟩⟩, some ⟨⟨11, 16⟩, ⟨11, 16⟩, []⟩, ⟨16, 17⟩⟩⟩,
    [.leaf ⟨18, 20⟩ (.word "fn")])

-- Written empty clauses are not omissions. This witness uses explicit trees.
example : Grammar.parseItemPrefix 20 emptyUnitTrees = .ok emptyUnitResult := by
  unfold emptyUnitTrees emptyUnitResult
  apply (Grammar.parseItemPrefix_genericUnitStruct_iff (by rfl)).mpr
  apply Grammar.GenericUnitStructPrefix.unit (afterName := emptyUnitInput.drop 1)
    (afterParams := emptyUnitInput.drop 3) (spacing := .alone) (semi := ⟨16, 17⟩)
  all_goals cbv

-- An item needs the enclosing item budget, but unit fields spend no module
-- descent fuel; the two header delegates still use the source EOF byte.
example : Grammar.parseDecoratedItem 20 1 [] emptyUnitTrees = .ok emptyUnitResult := by cbv
example : (Grammar.parseDecoratedItem 20 0 [] emptyUnitTrees).mapError
    (fun d => (d.phase, d.code, d.span)) = .error (.parse, .unsupported, ⟨0, 6⟩) := by cbv

#print axioms Grammar.parseItemPrefix_genericUnitStruct_iff

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "struct S<T,,U> {}" =
    some (.parse, .expected, ⟨11, 12⟩, "expected identifier") := by cbv
example : issue "struct S<T> where T: Tr U: Tr {}" =
    some (.parse, .expected, ⟨24, 25⟩, "expected + or end of bounds") := by cbv
example : issue "struct S<T> where , {}" =
    some (.parse, .expected, ⟨18, 19⟩, "expected identifier") := by cbv
example : issue "struct S<T> where T: Tr" =
    some (.parse, .expected, ⟨23, 23⟩, "expected struct field braces or ;") := by cbv
example : issue "mod m { struct S<T> where T: Tr }" =
    some (.parse, .expected, ⟨32, 32⟩, "expected struct field braces or ;") := by cbv
example : ((parseItemFile "struct S<T> {").mapError fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨13, 13⟩, some ⟨12, 13⟩) := by cbv
example : issue "struct S<T> { f: T g: T }" =
    some (.parse, .expected, ⟨19, 20⟩, "expected , or end of struct fields") := by cbv
example : issue "struct S<T>> {}" =
    some (.parse, .expected, ⟨11, 12⟩, "expected struct field braces or ;") := by cbv
example : (parseItemFile "struct S<T> {};").isOk = false := by cbv

-- Unsupported or malformed forms must not enter the generic unit branch.
example : ["struct S<T>(T);", "struct U<const N: usize>(u8) where u8: Copy;",
    "fn f() { struct U<const N: usize>; }", "struct W where u8: Copy <const N: usize>;",
    "struct U<const N: usize> where u8: Copy", "mod m { struct U<const N: usize> }", "r#struct U<>;",
    "fn f<T: Tr>() {}", "fn f<T>() where T: Tr {}",
    "fn f() { struct S<T> { f: T } }", "struct S<T = u8> {}",
    "struct S<T> where for<'a> T: Tr {}"].all (fun source => !(parseItemFile source).isOk) = true := by cbv

example : (parseFile "fn f<T>() {}").isOk = true := by cbv
example : (parseItemFile "struct S<T> {} fn f<T>() {}").isOk = true := by cbv
example : (parseFile "struct S<T> {} fn f<T>() {}").isOk = false := by cbv
example : (parseFile "struct U<const N: usize>; fn f() {}").isOk = false := by cbv

-- Header syntax does not check whether the parameters are used or bounds hold.
example : ["struct S<T>;", "struct L<'a>;", "struct F where String: Copy;"].all
    (fun source => (parseItemFile source).isOk) = true := by cbv

end Silmaril.Languages.Rust.Frontend
