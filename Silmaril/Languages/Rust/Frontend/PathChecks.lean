module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! Raw source regressions for identifier paths in expression and type positions. -/

namespace Silmaril.Languages.Rust.Frontend

private def identAt (start stop : Nat) (text : String) (raw : Bool := false) : Ident :=
  ⟨⟨start, stop⟩, text, raw⟩

private def segmentAt (start stop : Nat) (text : String) (raw : Bool := false) : PathSegment Ty :=
  ⟨identAt start stop text raw, none⟩

example : parseExpr "a::b" =
    .ok (.multiPath ⟨0, 4⟩ ⟨segmentAt 0 1 "a", ⟨⟨1, 3⟩, segmentAt 3 4 "b"⟩, []⟩) := by cbv

example : parseFile "fn f(x: a::b) {}" =
    .ok ⟨⟨0, 16⟩, [⟨⟨0, 16⟩, identAt 3 4 "f", [],
      [⟨⟨5, 12⟩, ⟨⟨5, 6⟩, identAt 5 6 "x", .immutable⟩,
        .multiPath ⟨8, 12⟩ ⟨segmentAt 8 9 "a", ⟨⟨9, 11⟩, segmentAt 11 12 "b"⟩, []⟩⟩],
      none, .mk ⟨14, 16⟩ [] none⟩]⟩ := by cbv

-- The callee stays unresolved. Each generic clause belongs to its own segment.
example : parseExpr "/*é*/ r#gen :: <x::Y<r#type::U>,>::b :: r#match::< >(x)" =
    .ok (.call ⟨7, 56⟩ (.multiPath ⟨7, 53⟩
      ⟨⟨identAt 7 12 "gen" true, some ⟨some ⟨13, 15⟩, ⟨16, 17⟩,
        [.multiPath ⟨17, 32⟩ ⟨segmentAt 17 18 "x", ⟨⟨18, 20⟩,
          ⟨identAt 20 21 "Y", some ⟨none, ⟨21, 22⟩,
            [.multiPath ⟨22, 31⟩ ⟨segmentAt 22 28 "type" true,
              ⟨⟨28, 30⟩, segmentAt 30 31 "U"⟩, []⟩], [], ⟨31, 32⟩⟩⟩⟩, []⟩],
        [⟨32, 33⟩], ⟨33, 34⟩⟩⟩,
       ⟨⟨34, 36⟩, segmentAt 36 37 "b"⟩,
       [⟨⟨38, 40⟩, ⟨identAt 41 48 "match" true, some ⟨some ⟨48, 50⟩,
          ⟨50, 51⟩, [], [], ⟨52, 53⟩⟩⟩⟩]⟩)
      [.path ⟨54, 55⟩ (identAt 54 55 "x") []]) := by cbv

-- This signature mixes direct and turbofish type arguments and adjacent closing angles.
example : parseFile "fn f<T>(x: a<T>::r#type::B::<c::D<>>) -> r#type::U::< > { x }" =
    .ok ⟨⟨0, 61⟩, [⟨⟨0, 61⟩, identAt 3 4 "f", [identAt 5 6 "T"],
      [⟨⟨8, 36⟩, ⟨⟨8, 9⟩, identAt 8 9 "x", .immutable⟩, .multiPath ⟨11, 36⟩
        ⟨⟨identAt 11 12 "a", some ⟨none, ⟨12, 13⟩,
          [.path ⟨13, 14⟩ (identAt 13 14 "T") []], [], ⟨14, 15⟩⟩⟩,
         ⟨⟨15, 17⟩, segmentAt 17 23 "type" true⟩,
         [⟨⟨23, 25⟩, ⟨identAt 25 26 "B", some ⟨some ⟨26, 28⟩, ⟨28, 29⟩,
           [.multiPath ⟨29, 35⟩ ⟨segmentAt 29 30 "c", ⟨⟨30, 32⟩,
             ⟨identAt 32 33 "D", some ⟨none, ⟨33, 34⟩, [], [], ⟨34, 35⟩⟩⟩⟩, []⟩],
           [], ⟨35, 36⟩⟩⟩⟩]⟩⟩],
      some (.multiPath ⟨41, 55⟩ ⟨segmentAt 41 47 "type" true, ⟨⟨47, 49⟩,
        ⟨identAt 49 50 "U", some ⟨some ⟨50, 52⟩, ⟨52, 53⟩, [], [], ⟨54, 55⟩⟩⟩⟩, []⟩),
      .mk ⟨56, 61⟩ [] (some (.path ⟨58, 59⟩ (identAt 58 59 "x") []))⟩]⟩ := by cbv

example : parseExpr "a :: b.m::<x::Y>()" =
    .ok (.methodCall ⟨0, 18⟩ (.multiPath ⟨0, 6⟩
      ⟨segmentAt 0 1 "a", ⟨⟨2, 4⟩, segmentAt 5 6 "b"⟩, []⟩)
      ⟨6, 7⟩ (identAt 7 8 "m") (some (⟨8, 16⟩, [.multiPath ⟨11, 15⟩
        ⟨segmentAt 11 12 "x", ⟨⟨12, 14⟩, segmentAt 14 15 "Y"⟩, []⟩])) ⟨16, 18⟩ []) := by cbv

-- Single-identifier paths retain their original AST, including explicit empty arguments.
example : parseExpr "id::<>(x)" =
    .ok (.call ⟨0, 9⟩ (.path ⟨0, 6⟩ (identAt 0 2 "id") [])
      [.path ⟨7, 8⟩ (identAt 7 8 "x") []]) := by cbv

example : (parseFile "fn f(x: a::<T>) {}").map (fun f => f.items.flatMap (·.params.map (·.ty))) =
    .ok [.path ⟨8, 14⟩ (identAt 8 9 "a") [.path ⟨12, 13⟩ (identAt 12 13 "T") []]] := by cbv

example : parseExpr "a::b::<N>" =
    .ok (.multiPath ⟨0, 9⟩ ⟨segmentAt 0 1 "a", ⟨⟨1, 3⟩,
      ⟨identAt 3 4 "b", some ⟨some ⟨4, 6⟩, ⟨6, 7⟩,
        [.path ⟨7, 8⟩ (identAt 7 8 "N") []], [], ⟨8, 9⟩⟩⟩⟩, []⟩) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (parseExpr "a : : b") = some (.parse, .trailingInput, ⟨2, 3⟩) := by cbv
example : issue (parseExpr "a:/*é*/:b") = some (.parse, .trailingInput, ⟨1, 2⟩) := by cbv
example : issue (parseFile "fn f(x: a : : b) {}") = some (.parse, .expected, ⟨10, 11⟩) := by cbv
example : issue (parseExpr "a::") = some (.parse, .expected, ⟨3, 3⟩) := by cbv
example : issue (parseFile "fn f(x: a::) {}") = some (.parse, .expected, ⟨11, 11⟩) := by cbv
example : issue (parseExpr "a:::b") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (parseExpr "a::<T>::<U>") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (parseExpr "a::b<T>") = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv
example : issue (parseExpr "a::b::<T U>") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (parseExpr "a::b::<T") = some (.parse, .expected, ⟨8, 8⟩) := by cbv

example : issue (parseFile "fn f(x: ::a::b) {}") = some (.parse, .unsupported, ⟨8, 10⟩) := by cbv
example : issue (parseExpr "<T as Tr>::m") = some (.parse, .unsupported, ⟨0, 1⟩) := by cbv
example : issue (parseExpr "crate::a") = some (.parse, .unsupported, ⟨0, 5⟩) := by cbv
example : issue (parseExpr "a::super") = some (.parse, .unsupported, ⟨3, 8⟩) := by cbv
example : issue (parseExpr "a::b::<'a>") = some (.parse, .unsupported, ⟨7, 8⟩) := by cbv
example : issue (parseExpr "a::b::<{1}>") = some (.parse, .unsupported, ⟨7, 10⟩) := by cbv
example : issue (parseExpr "a::b::<1>") = some (.parse, .unsupported, ⟨7, 8⟩) := by cbv
example : issue (parseExpr "a::b::<\"s\">") = some (.parse, .unsupported, ⟨7, 10⟩) := by cbv
example : issue (parseExpr "a::b::<T=U>") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (parseExpr "a::b!()") = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv
example : issue (parseFile "fn f(x: a::B(T)) {}") = some (.parse, .unsupported, ⟨12, 15⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
