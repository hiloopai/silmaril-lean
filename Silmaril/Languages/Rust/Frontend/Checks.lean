module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Syntax.Fixtures
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Syntax.Defs

/-! Kernel-checked reductions from source strings to ASTs and diagnostics.
`cbv` uses the scanner's recursion equations to reduce concrete inputs. -/

namespace Silmaril.Languages.Rust.Frontend

example : parseExpr "&x" = .ok Fixtures.sharedBorrow := by cbv
example : parseExpr "&mut *p" = .ok Fixtures.mutableBorrow := by cbv
example : parseExpr "*p" = .ok Fixtures.readDeref := by cbv
example : parseExpr "*p = y" = .ok Fixtures.assignDeref := by cbv

example : parseExpr "{ let mut x = 0; let p = &mut x; *p = 1; *p }" =
    .ok (.block Fixtures.borrowWriteRead) := by cbv

example : parseExpr "{ id(x); }" = .ok (.block Fixtures.callStatement) := by cbv
example : parseExpr "{ id(x) }" = .ok (.block Fixtures.callTail) := by cbv
example : parseExpr "{ ; () }" =
    .ok (.block ⟨⟨0, 8⟩, [.empty ⟨2, 3⟩], some (.unit ⟨4, 6⟩)⟩) := by cbv

private def identitySource := "fn id<T>(x: T) -> T { x }"

example : parseFile identitySource = .ok ⟨⟨0, 25⟩, [Fixtures.genericIdentity]⟩ := by cbv

example : (parseFile "fn f<T, r#gen,>() {} fn g<>() {} fn h() {}").map
    (fun file => file.items.map FnItem.typeParams) =
    .ok [[⟨⟨5, 6⟩, "T", false⟩, ⟨⟨8, 13⟩, "gen", true⟩], [], []] := by cbv

example : parseExpr "(id::<T>)(x,)" = .ok Fixtures.explicitInstantiation := by cbv

example :
    (match parseFile (identitySource ++ "\nfn use_id(x: u8) -> u8 { id::<u8>(x) }\n") with
    | .ok ⟨fileSpan, [id, useId]⟩ => some (fileSpan, id, useId.name, useId.body.tail)
    | _ => none) =
    some (⟨0, 65⟩, Fixtures.genericIdentity, ⟨⟨29, 35⟩, "use_id", false⟩,
      some (.call ⟨51, 62⟩
        (.path ⟨51, 59⟩ ⟨⟨51, 53⟩, "id", false⟩ [.path ⟨56, 58⟩ ⟨⟨56, 58⟩, "u8", false⟩ []])
        [.path ⟨60, 61⟩ ⟨⟨60, 61⟩, "x", false⟩ []])) := by cbv

-- The block and call groups survive trivia removal, and spans count UTF-8 bytes.
example : parseExpr "{ /*é/*🦀*/x*/ (id)(x) } //λ" =
    .ok (.block ⟨⟨0, 27⟩, [], some (.call ⟨18, 25⟩
      (.paren ⟨18, 22⟩ (.path ⟨19, 21⟩ ⟨⟨19, 21⟩, "id", false⟩ []))
      [.path ⟨23, 24⟩ ⟨⟨23, 24⟩, "x", false⟩ []])⟩) := by cbv

example : parseExpr "/*é*/ r#gen" = .ok (.path ⟨7, 12⟩ ⟨⟨7, 12⟩, "gen", true⟩ []) := by cbv

private def pathAt (start stop : Nat) (name : String) : Expr :=
  let span : Span := ⟨start, stop⟩
  .path span ⟨span, name, false⟩ []

example :
    (match parseFile "fn update(cell: &Cell<u8>, v: u8) -> u8 { cell.set(v); cell.get() }" with
    | .ok ⟨_, [item]⟩ => some item.body
    | _ => none) =
    some (.mk ⟨40, 67⟩
      [.exprSemi ⟨42, 54⟩ (.methodCall ⟨42, 53⟩ (pathAt 42 46 "cell")
        ⟨46, 47⟩ ⟨⟨47, 50⟩, "set", false⟩ none ⟨50, 53⟩ [pathAt 51 52 "v"])]
      (some (.methodCall ⟨55, 65⟩ (pathAt 55 59 "cell")
        ⟨59, 60⟩ ⟨⟨60, 63⟩, "get", false⟩ none ⟨63, 65⟩ []))) := by cbv

example : parseExpr "f(x).m::<T>(y).n()" =
    .ok (.methodCall ⟨0, 18⟩
      (.methodCall ⟨0, 14⟩ (.call ⟨0, 4⟩ (pathAt 0 1 "f") [pathAt 2 3 "x"])
        ⟨4, 5⟩ ⟨⟨5, 6⟩, "m", false⟩ (some (⟨6, 11⟩, [.path ⟨9, 10⟩ ⟨⟨9, 10⟩, "T", false⟩ []]))
        ⟨11, 14⟩ [pathAt 12 13 "y"])
      ⟨14, 15⟩ ⟨⟨15, 16⟩, "n", false⟩ none ⟨16, 18⟩ []) := by cbv

example : parseExpr "/*é*/ ({ { cell } }).r#gen::<T,&U,>(x,y,)(z)" =
    .ok (.call ⟨7, 45⟩
      (.methodCall ⟨7, 42⟩
        (.paren ⟨7, 21⟩ (.block ⟨⟨8, 20⟩, [], some (.block ⟨⟨10, 18⟩, [],
          some (pathAt 12 16 "cell")⟩)⟩))
        ⟨21, 22⟩ ⟨⟨22, 27⟩, "gen", true⟩
        (some (⟨27, 36⟩, [.path ⟨30, 31⟩ ⟨⟨30, 31⟩, "T", false⟩ [],
          .ref ⟨32, 34⟩ none .immutable (.path ⟨33, 34⟩ ⟨⟨33, 34⟩, "U", false⟩ [])]))
        ⟨36, 42⟩ [pathAt 37 38 "x", pathAt 39 40 "y"])
      [pathAt 43 44 "z"]) := by cbv

example : parseExpr "{ { cell }.set(v); cell.get() }" =
    .ok (.block ⟨⟨0, 31⟩,
      [.exprSemi ⟨2, 18⟩ (.methodCall ⟨2, 17⟩ (.block ⟨⟨2, 10⟩, [], some (pathAt 4 8 "cell")⟩)
        ⟨10, 11⟩ ⟨⟨11, 14⟩, "set", false⟩ none ⟨14, 17⟩ [pathAt 15 16 "v"])],
      some (.methodCall ⟨19, 29⟩ (pathAt 19 23 "cell")
        ⟨23, 24⟩ ⟨⟨24, 27⟩, "get", false⟩ none ⟨27, 29⟩ [])⟩) := by cbv

example : parseExpr "x = y = *cell.get()" =
    .ok (.assign ⟨0, 19⟩ (pathAt 0 1 "x") (.assign ⟨4, 19⟩ (pathAt 4 5 "y")
      (.deref ⟨8, 19⟩ (.methodCall ⟨9, 19⟩ (pathAt 9 13 "cell")
        ⟨13, 14⟩ ⟨⟨14, 17⟩, "get", false⟩ none ⟨17, 19⟩ [])))) := by cbv

example : parseExpr "cell.m::<>()" =
    .ok (.methodCall ⟨0, 12⟩ (pathAt 0 4 "cell")
      ⟨4, 5⟩ ⟨⟨5, 6⟩, "m", false⟩ (some (⟨6, 10⟩, [])) ⟨10, 12⟩ []) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) :
    Option (Phase × ErrorCode × Span × Option Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

-- Lexing reports its error before the unmatched delimiter reaches grouping.
example : issue (parseExpr ") /*🦀") =
    some (.lex, .unterminatedComment, ⟨2, 8⟩, none) := by cbv
example : issue (parseFile "fn r#self() {}") =
    some (.lex, .invalidLexeme, ⟨3, 9⟩, none) := by cbv

example : issue (parseExpr "/*é*/{)") =
    some (.group, .mismatchedClose, ⟨7, 8⟩, some ⟨6, 7⟩) := by cbv
example : issue (parseFile "({ //é\r\n") =
    some (.group, .unclosedGroup, ⟨9, 9⟩, some ⟨1, 2⟩) := by cbv

example : issue (parseFile "fn gen() {}") = some (.parse, .expected, ⟨3, 6⟩, none) := by cbv
example : issue (parseFile "fn f<gen>() {}") = some (.parse, .expected, ⟨5, 8⟩, none) := by cbv
example : issue (parseFile "fn f<T, r#T>() {}") = some (.parse, .expected, ⟨8, 11⟩, none) := by cbv

-- Canonically equivalent spellings stay distinct in the AST and duplicate check.
#guard match parseFile "fn r#東京(é: T, é: T) { é }" with
  | .ok ⟨⟨0, 34⟩, [item]⟩ =>
    decide (item.name = ⟨⟨3, 11⟩, "東京", true⟩ ∧
      item.params.map (·.binder.name) = [⟨⟨12, 14⟩, "é", false⟩, ⟨⟨19, 22⟩, "é", false⟩]) &&
    match item.body.tail with
    | some (.path ⟨29, 32⟩ ⟨⟨29, 32⟩, "é", false⟩ []) => true
    | _ => false
  | _ => false

#guard issue (parseFile "fn f(é: T, r#é: T) {}") =
  some (.parse, .expected, ⟨12, 16⟩, none)

#guard match parseExpr "genλ" with
  | .ok (.path ⟨0, 5⟩ ⟨⟨0, 5⟩, "genλ", false⟩ []) => true
  | _ => false

example : issue (parseFile "fn _() {}") = some (.parse, .expected, ⟨3, 4⟩, none) := by cbv
#guard issue (parseFile "fn λ#tag() {}") = some (.lex, .unsupported, ⟨3, 6⟩, none)
#guard issue (parseFile "fn ́x() {}") = some (.lex, .unsupported, ⟨3, 5⟩, none)
#guard issue (parseFile "fn r#́x() {}") = some (.lex, .unsupported, ⟨3, 7⟩, none)

-- Trivia breaks punctuation adjacency even though grouping discards it.
example : issue (parseExpr "id:/*é*/:<T>") = some (.parse, .trailingInput, ⟨2, 3⟩, none) := by cbv
example : issue (parseFile "fn f() -/*é*/> T {}") = some (.parse, .expected, ⟨7, 8⟩, none) := by cbv
example : issue (parseFile "fn f() {} tail") = some (.parse, .trailingInput, ⟨10, 14⟩, none) := by cbv

-- EOF diagnostics use the physical source end or the current group's closing byte.
example : issue (parseFile "fn f() //λ") = some (.parse, .expected, ⟨11, 11⟩, none) := by cbv
example : issue (parseExpr "{ let x = y /*é*/ }") =
    some (.parse, .expected, ⟨19, 19⟩, none) := by cbv

example : parseExpr "cell.get //λ" =
    .error ⟨.parse, .expected, ⟨13, 13⟩, none, "expected method argument group"⟩ := by cbv
example : parseExpr "cell.field.get()" =
    .error ⟨.parse, .expected, ⟨10, 11⟩, none, "expected method argument group"⟩ := by cbv
example : parseExpr "cell.set::<T U>(v)" =
    .error ⟨.parse, .expected, ⟨13, 14⟩, none, "expected , or >"⟩ := by cbv
example : parseExpr "cell.set::<T>(x y)" =
    .error ⟨.parse, .expected, ⟨16, 17⟩, none, "expected ,"⟩ := by cbv
example : parseExpr "cell.m: :<T>()" =
    .error ⟨.parse, .expected, ⟨6, 7⟩, none, "expected method argument group"⟩ := by cbv
example : issue (parseExpr "cell..get()") =
    some (.parse, .trailingInput, ⟨4, 5⟩, none) := by cbv

end Silmaril.Languages.Rust.Frontend
