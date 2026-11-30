module

import Silmaril.Languages.Rust.Grammar.Thms
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Syntax.Fixtures

/-! Kernel-reduced regressions with explicit source token trees. -/

namespace Silmaril.Languages.Rust.Grammar

private def w (start : Nat) (text : String) : TokenTree :=
  .leaf ⟨start, start + text.utf8ByteSize⟩ (.word text)

private def decimal (start : Nat) (text : String) : TokenTree :=
  .leaf ⟨start, start + text.utf8ByteSize⟩ (.decimal text)

private def p (start : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def g (delim : Delimiter) (start close : Nat) (children : List TokenTree) : TokenTree :=
  .group delim ⟨start, start + 1⟩ ⟨close, close + 1⟩ children

private def failure {α : Type} (result : Except Diagnostic α) :
    Option (Phase × ErrorCode × Span × Option Span × String) :=
  match result with
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan, d.message)
  | .ok _ => none

-- These trees and the AST-side fixtures describe the same source snippets.
example : parseExprTrees 2 [p 0 '&', w 1 "x"] = .ok Fixtures.sharedBorrow := rfl

example : parseExprTrees 7 [p 0 '&', w 1 "mut", p 5 '*', w 6 "p"] =
    .ok Fixtures.mutableBorrow := rfl

example : parseExprTrees 6 [p 0 '*', w 1 "p", p 3 '=', w 5 "y"] =
    .ok Fixtures.assignDeref := rfl

example :
    parseExprTrees 45 [g .brace 0 44
      [w 2 "let", w 6 "mut", w 10 "x", p 12 '=', decimal 14 "0", p 15 ';',
       w 17 "let", w 21 "p", p 23 '=', p 25 '&', w 26 "mut", w 30 "x", p 31 ';',
       p 33 '*', w 34 "p", p 36 '=', decimal 38 "1", p 39 ';',
       p 41 '*', w 42 "p"]] = .ok (.block Fixtures.borrowWriteRead) := rfl

example : parseExprTrees 10 [g .brace 0 9 [w 2 "id", g .paren 4 6 [w 5 "x"], p 7 ';']] =
    .ok (.block Fixtures.callStatement) := rfl

example : parseExprTrees 9 [g .brace 0 8 [w 2 "id", g .paren 4 6 [w 5 "x"]]] =
    .ok (.block Fixtures.callTail) := rfl

private def idTokens : List TokenTree :=
  [w 0 "fn", w 3 "id", p 5 '<', w 6 "T", p 7 '>',
   g .paren 8 13 [w 9 "x", p 10 ':', w 12 "T"], p 15 '-' .joint, p 16 '>',
   w 18 "T", g .brace 20 24 [w 22 "x"]]

example : parseFileTrees 28 idTokens = .ok ⟨⟨0, 28⟩, [Fixtures.genericIdentity]⟩ := rfl

private def instantiateTokens : List TokenTree :=
  [g .paren 0 8 [w 1 "id", p 3 ':' .joint, p 4 ':' .joint, p 5 '<', w 6 "T", p 7 '>'],
   g .paren 9 12 [w 10 "x", p 11 ',']]

example : parseExprTrees 13 instantiateTokens = .ok Fixtures.explicitInstantiation := rfl

-- fn id<T>(x: T) -> T { x }
-- fn use_id(x: u8) -> u8 { id::<u8>(x) }
private def genericUseFile : List TokenTree :=
  idTokens ++
    [w 26 "fn", w 29 "use_id", g .paren 35 41 [w 36 "x", p 37 ':', w 39 "u8"],
     p 43 '-' .joint, p 44 '>', w 46 "u8",
     g .brace 49 63 [w 51 "id", p 53 ':' .joint, p 54 ':' .joint, p 55 '<', w 56 "u8",
       p 58 '>', g .paren 59 61 [w 60 "x"]]]

example :
    (match parseFileTrees 65 genericUseFile with
    | .ok ⟨fileSpan, [id, useId]⟩ =>
      match useId.body.tail with
      | some (.call span (.path _ callee [.path _ argTy []]) [.path _ arg []]) =>
        some (fileSpan, id.span, useId.span, span, useId.name.text, callee.text, argTy.text, arg.text)
      | _ => none
    | _ => none) =
      some (⟨0, 65⟩, ⟨0, 25⟩, ⟨26, 64⟩, ⟨51, 62⟩, "use_id", "id", "u8", "x") := rfl

-- fn r#gen<U,T,>(mut x: Pair<T,Wrap<U>>, y: &'static mut (),) {}
private def orderedFn : List TokenTree :=
  [w 0 "fn", w 3 "r#gen", p 8 '<', w 9 "U", p 10 ',', w 11 "T", p 12 ',' .joint, p 13 '>',
   g .paren 14 58 [w 15 "mut", w 19 "x", p 20 ':', w 22 "Pair", p 26 '<', w 27 "T",
     p 28 ',', w 29 "Wrap", p 33 '<', w 34 "U", p 35 '>' .joint, p 36 '>' .joint,
     p 37 ',', w 39 "y", p 40 ':', p 42 '&', p 43 '\'' .joint, w 44 "static",
     w 51 "mut", g .paren 55 56 [], p 57 ','],
   g .brace 60 61 []]

example :
    (match parseFileTrees 62 orderedFn with
    | .ok ⟨_, [⟨_, name, [u, t], [x, y], none, _⟩]⟩ =>
      match x.ty, y.ty with
      | .path span pair [.path _ first [], .path _ wrap [.path _ second []]],
        .ref refSpan (some lt) .mutable (.unit unitSpan) =>
        some (name, u.text, t.text, x.binder.name.text, x.binder.mutability, y.binder.name.text,
          span, pair.text, first.text, wrap.text, second.text, refSpan, lt, unitSpan)
      | _, _ => none
    | _ => none) =
      some (⟨⟨3, 8⟩, "gen", true⟩, "U", "T", "x", .mutable, "y",
        ⟨22, 37⟩, "Pair", "T", "Wrap", "U", ⟨42, 57⟩, ⟨⟨43, 50⟩, "static"⟩, ⟨55, 57⟩) := rfl

-- A call binds tighter than dereference. The unparenthesized assignment spine goes right.
example :
    (match parseExprTrees 14 [p 0 '*', w 1 "f", g .paren 2 4 [w 3 "x"], p 6 '=',
      w 8 "y", p 10 '=', w 12 "z"] with
    | .ok (.assign span (.deref derefSpan (.call callSpan _ [_])) (.assign rhsSpan _ _)) =>
      some (span, derefSpan, callSpan, rhsSpan)
    | _ => none) = some (⟨0, 13⟩, ⟨0, 5⟩, ⟨1, 5⟩, ⟨8, 13⟩) := rfl

example :
    (match parseExprTrees 6 [g .brace 0 5 [p 1 ';', g .paren 3 4 []]] with
    | .ok (.block (.mk _ [.empty semi] (some (.unit unit)))) => some (semi, unit)
    | _ => none) = some (⟨1, 2⟩, ⟨3, 5⟩) := rfl

-- Edition keywords and the raw-identifier restrictions.
example : failure (parseFileTrees 11 [w 0 "fn", w 3 "gen", g .paren 6 7 [], g .brace 9 10 []]) =
    some (.parse, .expected, ⟨3, 6⟩, none, "expected identifier") := rfl

example : failure (parseExprTrees 6 [w 0 "r#self"]) =
    some (.parse, .expected, ⟨0, 6⟩, none, "expected identifier") := rfl

example : failure (parseExprTrees 3 [w 0 "r#_"]) =
    some (.parse, .expected, ⟨0, 3⟩, none, "expected identifier") := rfl

-- No comma between parameters or arguments.
example :
    failure (parseFileTrees 18 [w 0 "fn", w 3 "f",
      g .paren 4 14 [w 5 "x", p 6 ':', w 8 "T", w 10 "y", p 11 ':', w 13 "T"],
      g .brace 16 17 []]) = some (.parse, .expected, ⟨10, 11⟩, none, "expected ,") := rfl

example : failure (parseExprTrees 6 [w 0 "f", g .paren 1 5 [w 2 "x", w 4 "y"]]) =
    some (.parse, .expected, ⟨4, 5⟩, none, "expected ,") := rfl

example :
    failure (parseExprTrees 9 [w 0 "f", p 1 ':' .joint, p 2 ':' .joint,
      p 3 '<', w 4 "T", w 6 "U", p 7 '>']) =
      some (.parse, .expected, ⟨6, 7⟩, none, "expected , or >") := rfl

-- No semicolon after an initialized let, including at a physical group boundary.
example : failure (parseExprTrees 17 [g .brace 0 12 [w 2 "let", w 6 "x", p 8 '=', w 10 "y"]]) =
    some (.parse, .expected, ⟨12, 12⟩, none, "expected ;") := rfl

example : failure (parseExprTrees 8 [g .brace 0 6 [w 2 "x", w 4 "y"]]) =
    some (.parse, .expected, ⟨4, 5⟩, none, "expected ; or end of block") := rfl

example : failure (parseExprTrees 7 [g .paren 0 4 [w 1 "x", p 3 '='], w 6 "y"]) =
    some (.parse, .expected, ⟨4, 4⟩, none, "expected expression") := rfl

example : failure (parseFileTrees 8 [w 0 "fn", w 3 "f", g .bracket 4 5 [], g .brace 6 7 []]) =
    some (.parse, .expected, ⟨4, 6⟩, none, "expected parameter group") := rfl

example : failure (parseFileTrees 34 (idTokens ++ [w 26 "tail"])) =
    some (.parse, .trailingInput, ⟨26, 30⟩, none, "trailing input") := rfl

example : failure (parseFileTrees 10 [w 2 "fn", w 5 "f", g .paren 6 7 []]) =
    some (.parse, .expected, ⟨10, 10⟩, none, "expected brace group") := rfl

-- The physically separated characters cannot be glued into :: or ->.
example :
    failure (parseExprTrees 8 [w 0 "f", p 1 ':', p 3 ':' .joint, p 4 '<', w 5 "T", p 6 '>']) =
      some (.parse, .trailingInput, ⟨1, 2⟩, none, "trailing input") := rfl

example :
    failure (parseFileTrees 17 [w 0 "fn", w 3 "f", g .paren 4 5 [],
      p 7 '-', p 9 '>', w 11 "T", g .brace 13 14 []]) =
      some (.parse, .expected, ⟨7, 8⟩, none, "expected ->") := rfl

-- A joint equality token is not a plain assignment.
example : failure (parseExprTrees 6 [w 0 "x", p 2 '=' .joint, p 3 '=', w 5 "y"]) =
    some (.parse, .trailingInput, ⟨2, 3⟩, none, "trailing input") := rfl

example :
    failure (parseFileTrees 15 [w 0 "fn", w 3 "f", p 4 '<', w 5 "T", p 6 ',',
      w 7 "r#T", p 10 '>', g .paren 11 12 [], g .brace 13 14 []]) =
      some (.parse, .expected, ⟨7, 10⟩, none, "duplicate parameter name") := rfl

private def fnSuffix : List TokenTree := [g .paren 13 14 [], g .brace 16 17 []]

private def fnTypeParams : List TokenTree :=
  [p 0 '<', w 1 "T", p 2 ',', w 4 "r#gen", p 9 ',' .joint, p 10 '>'] ++ fnSuffix

private def fnTypeParamNames : List Ident := [⟨⟨1, 2⟩, "T", false⟩, ⟨⟨4, 9⟩, "gen", true⟩]

example : FnTypeParams fnTypeParams fnTypeParamNames fnSuffix :=
  .present (.comma (.plain rfl (by decide) (by decide) rfl)
    (.comma (.raw rfl (by decide) (by decide) rfl) .close)) (by decide)

example : parseFnTypeParams 3 18 fnTypeParams = .ok (fnTypeParamNames, fnSuffix) :=
  parseFnTypeParams_complete
    (.present (.comma (.plain rfl (by decide) (by decide) rfl)
      (.comma (.raw rfl (by decide) (by decide) rfl) .close)) (by decide)) (by decide)

example : FnTypeParams (p 0 '<' .joint :: p 1 '>' :: fnSuffix) [] fnSuffix :=
  .present .close List.nodup_nil

example : FnTypeParams fnSuffix [] fnSuffix :=
  .omitted (by intro span spacing suffix h; cases h)

example : parseFnTypeParams 0 18 fnSuffix = .ok ([], fnSuffix) := rfl

example : failure (parseFnTypeParams 2 18 fnTypeParams) =
    some (.parse, .unsupported, ⟨10, 11⟩, none, "parser recursion budget exhausted") := rfl

-- A missing comma has no derivation, regardless of the proposed AST or suffix.
example (names : List Ident) (rest : List TokenTree) :
    ¬ FnTypeParams ([p 0 '<', w 1 "T", w 3 "U", p 4 '>'] ++ fnSuffix) names rest := by
  intro h
  cases h with
  | omitted absent => exact absent _ _ _ rfl
  | present params _ => cases params

example (name : Ident) : ¬ FnTypeParamIdent ⟨1, 4⟩ "gen" name := by
  intro h
  cases h with
  | plain _ _ _ allowed => cases (show true = false from allowed)
  | raw prefixed _ _ _ => cases (show none = some _ from prefixed)

example : ¬ FnTypeParams ([p 0 '<', w 1 "T", p 2 ',', w 3 "r#T", p 6 '>'] ++ fnSuffix)
    [⟨⟨1, 2⟩, "T", false⟩, ⟨⟨3, 6⟩, "T", true⟩] fnSuffix := by
  intro h
  cases h with
  | present _ unique => exact (by decide : ¬ (["T", "T"] : List String).Nodup) unique

end Silmaril.Languages.Rust.Grammar
