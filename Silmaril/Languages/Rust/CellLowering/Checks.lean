module

import Silmaril.Languages.Rust.CellLowering.Thms
import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.CellLowering.Lower
meta import Silmaril.Languages.Rust.Frontend.Defs

/-! Source text fixtures through the Rust 2024 v1 lexer, grouping, and grammar. -/

namespace Silmaril.Languages.Rust.CellLowering

open Silmaril.Semantics.Rust

private def wrappers : String :=
  "fn put(c: &Cell<i32>, n: i32) { impl_set(c, n) }\n" ++
  "fn peek(c: &Cell<i32>) -> i32 { impl_get(c) }\n" ++
  "fn read_word(w: &i32) -> i32 { *w }\n"

private def bindings : List Binding :=
  [⟨"put", .set⟩, ⟨"peek", .get⟩, ⟨"read_word", .read⟩]

private def checked (source : String) (inputs : List Value) (imports : List Binding := bindings) :
    Option (Except SourceError Plan) := do
  let file ← (Frontend.parseFile source).toOption
  let item ← file.items.getLast?
  return (lower ⟨file.items, imports⟩ item inputs).map Subtype.val

private def aliasSource : String :=
  wrappers ++
  "fn test(left: &Cell<i32>, right: &Cell<i32>, word: &i32) -> i32 {\n" ++
  "    peek(right); ; (r#put)((left), 2_0); read_word(word); peek(right)\n" ++
  "}\n"

private def aliasInputs : List Value := [.cellRef 0, .cellRef 2, .sharedRef 1]
private def initial : RustBelt.State := ⟨[1, 0, 1], [.ordinary 19, .cell 0]⟩
private def final : RustBelt.State := ⟨[1, 0, 1], [.ordinary 19, .cell 20]⟩

private def lowered (source : String) (inputs : List Value) (imports : List Binding := bindings) :
    Option Plan :=
  (checked source inputs imports).bind Except.toOption

private def actions (source : String) (inputs : List Value) : Option (List RustBelt.Action) :=
  (lowered source inputs).map Plan.actions

private def outcome (source : String) (inputs : List Value) (state : RustBelt.State := initial)
    (imports : List Binding := bindings) :
    Option (RustBelt.Fault ⊕ (RustBelt.State × List RustBelt.Observation)) := do
  match (← lowered source inputs imports).replay state with
  | .error fault => return .inl fault
  | .ok replay => return .inr replay

private def sourceDiagnostic (source : String) (inputs : List Value) (imports : List Binding) :
    Option SourceError :=
  match checked source inputs imports with
  | some (.error diagnostic) => some diagnostic
  | _ => none

private def rejected (source : String) (inputs : List Value) (imports : List Binding := bindings) :
    Option ErrorCode :=
  (sourceDiagnostic source inputs imports).map SourceError.code

#guard (["let _ = 0;", "let C(Some(x), _) = 0;"] : List String).all fun stmt =>
  sourceDiagnostic ("fn f(){" ++ stmt ++ "}") [] [] ==
    some ⟨⟨7, 7 + stmt.utf8ByteSize⟩, .unsupportedStatement⟩

#guard sourceDiagnostic "fn f(){unsafe extern {}}" [] [] ==
  some ⟨⟨7, 23⟩, .unsupportedStatement⟩

#guard sourceDiagnostic "fn f(x:&i32){&raw const x}" [.sharedRef 0] [] =
  some ⟨⟨13, 25⟩, .unsupportedRawBorrow⟩

#guard sourceDiagnostic "fn f(x:&i32){(&raw mut x)();}" [.sharedRef 0] [] =
  some ⟨⟨14, 24⟩, .unsupportedRawBorrow⟩

#guard sourceDiagnostic (wrappers ++ "fn f(x:&i32){read_word(&raw const x);}") [.sharedRef 0] bindings =
  some ⟨⟨154, 166⟩, .unsupportedRawBorrow⟩

#guard (["0b1", "0o7", "0xF", "1e2"] : List String).all fun spelling =>
  let beforeLiteral := wrappers ++ "fn f(c:&Cell<i32>){put(c,("
  let start := beforeLiteral.utf8ByteSize
  sourceDiagnostic (beforeLiteral ++ spelling ++ "));}") [.cellRef 0] bindings ==
    some ⟨⟨start, start + spelling.utf8ByteSize⟩, .unsupportedNumericLiteral⟩

#guard sourceDiagnostic "fn f(){(0o7)();}" [] [] =
  some ⟨⟨8, 11⟩, .unsupportedNumericLiteral⟩

#guard sourceDiagnostic "fn f(){1e2}" [] [] =
  some ⟨⟨7, 10⟩, .unsupportedNumericLiteral⟩

#guard (["loop {}", "'r#λ: loop {}", "break 'missing 1", "continue 'missing",
    "while p {}", "while let Some(x) = y {}", "for x in r#in {}",
    "for _ in xs {}", "for mut x in xs {}", "for C(Some(x), _) in xs {}",
    "break", "break 1", "continue"] : List String).all
    fun expr =>
      sourceDiagnostic ("fn f(){" ++ expr ++ "}") [] [] ==
        some ⟨⟨7, 7 + expr.utf8ByteSize⟩, .unsupportedControlFlow⟩

#guard actions aliasSource aliasInputs =
    some [⟨2, .get⟩, ⟨0, .set 20⟩, ⟨1, .read⟩, ⟨2, .get⟩]

#guard (lowered aliasSource aliasInputs).map (List.map LocatedCall.span) =
    some [⟨201, 212⟩, ⟨216, 236⟩, ⟨238, 253⟩, ⟨255, 266⟩]

#guard outcome aliasSource aliasInputs =
    some (.inr (final, [.value 0, .unit, .value 19, .value 20]))

-- This explicit test import requests the modeled forbidden ordinary shared write.
#guard outcome
    (wrappers ++ "fn try_write(w: &i32, n: i32) { test_write(w, n) }
      fn test(c: &Cell<i32>, w: &i32, bad: &Cell<i32>) {
        put(c, 20); try_write(w, 20); peek(bad);
      }")
    [.cellRef 0, .sharedRef 1, .cellRef 7] initial (bindings ++ [⟨"try_write", .sharedWrite⟩]) =
    some (.inl (.writeThroughShared 1))

-- Source sorts do not certify the caller's runtime handle table or slot tags.
#guard outcome
    (wrappers ++ "fn test(c: &Cell<i32>) { put(c, 20); }") [.cellRef 1] =
    some (.inl (.expectedCell 1))

#guard outcome
    (wrappers ++ "fn test(c: &Cell<i32>) -> i32 { peek(c) }") [.cellRef 7] =
    some (.inl (.unknownHandle 7))

#guard outcome
    (wrappers ++ "fn test(w: &i32) -> i32 { read_word(w) }") [.sharedRef 0] =
    some (.inl (.expectedOrdinary 0))

#guard outcome
    (wrappers ++ "fn test(c: &Cell<i32>) -> i32 { peek(c) }") [.cellRef 0]
    ⟨[5], [.ordinary 19, .cell 0]⟩ =
    some (.inl (.missingSlot 5))

#guard rejected (wrappers ++ "fn test(c: &i32) { put(c, 20); }") [.sharedRef 1] =
    some .wrongArgumentType

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, c); }") [.cellRef 0] =
    some .wrongArgumentType

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(20, c); }") [.cellRef 0] =
    some .wrongArgumentType

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c); }") [.cellRef 0] =
    some .wrongArity

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { peek(c, 1); }") [.cellRef 0] =
    some .wrongArity

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, 2147483648); }") [.cellRef 0] =
    some .literalOutOfRange

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, missing); }") [.cellRef 0] =
    some .unresolvedOperand

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, 20); }") [.sharedRef 1] =
    some .wrongEntryType

-- Every written lifetime remains outside the closed Cell type interpretation.
#guard ["'a", "'_", "'static", "'λ", "'r#gen", "'r#static"].all fun lifetime =>
  rejected ("fn test(c: &" ++ lifetime ++ " Cell<i32>) {}") [.cellRef 0] == some .wrongEntryType

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, 20); }") [] =
    some .wrongEntryArity

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { peek(c) }") [.cellRef 0] =
    some .wrongResultType

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) -> i32 { put(c, 20); }") [.cellRef 0] =
    some .wrongResultType

#guard rejected (wrappers ++ "fn test<T>(c: &Cell<i32>) { put(c, 20); }") [.cellRef 0] =
    some .unsupportedEntry

#guard (checked "struct S<T> {} fn test() {}" [] []).isNone

-- The v1 parser rejects duplicate parameter names; `openEntry` also guards hand-built ASTs.
#guard
  let zero : Span := ⟨0, 0⟩
  let param : Param :=
    ⟨zero, ⟨zero, ⟨zero, "c", false⟩, .immutable⟩, .path zero ⟨zero, "i32", false⟩ []⟩
  let entry : FnItem := ⟨zero, ⟨zero, "test", false⟩, [], [param, param], none, .mk zero [] none⟩
  match lower ⟨[entry], bindings⟩ entry [.word 0, .word 1] with
  | .error diagnostic => diagnostic.code == .duplicateParameter
  | .ok _ => false

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { let x = 1; put(c, 20); }") [.cellRef 0] =
    some .unsupportedStatement

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { c; }") [.cellRef 0] =
    some .expectedDirectCall

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, peek(c)); }") [.cellRef 0] =
    some .unsupportedOperand

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { peek::<i32>(c); }") [.cellRef 0] =
    some .unexpectedTypeArguments

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) -> i32 { (::peek)(c) }") [.cellRef 0] =
    some .unsupportedPath

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(self::c, 20); }") [.cellRef 0] =
    some .unsupportedPath

#guard rejected "fn test(c: &::Cell<i32>) {}" [.cellRef 0] = some .wrongEntryType

#guard rejected "fn test() -> Self {}" [] = some .unsupportedEntry

-- Shared syntax accepts these types, while the closed Cell signatures retain their cases.
#guard (lowered "fn test(x: i32) -> () {}" [.word 0]).isSome

#guard ["(i32)", "(i32,)", "[i32]", "[i32; 1]", "*const i32", "*mut i32",
    "&(i32)", "&Cell<(i32)>", "<T as Tr>::Word"].all fun ty =>
  rejected ("fn test(x: " ++ ty ++ ") {}") [.word 0] == some .wrongEntryType

#guard rejected "fn test() -> (()) {}" [] = some .unsupportedEntry

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { (<T as Tr>::put)(c, 20); }") [.cellRef 0] =
  some .unsupportedPath

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, <T>::WORD); }") [.cellRef 0] =
  some .unsupportedPath

#guard rejected ("fn peek(c: &Cell<(i32)>) -> i32 {} " ++
    "fn test(c: &Cell<i32>) -> i32 { peek(c) }") [.cellRef 0] = some .wrongImportSignature

#guard rejected (wrappers ++ "fn test(put: &Cell<i32>) { put(put, 20); }") [.cellRef 0] =
    some .shadowedImport

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, 20); }") [.cellRef 0] [] =
    some .unresolvedImport

#guard rejected "fn test(c: &Cell<i32>) { put(c, 20); }" [.cellRef 0] =
    some .unresolvedDeclaration

#guard rejected
    "fn put(c: &Cell<i32>, n: i32) -> i32 { n } fn test(c: &Cell<i32>) { put(c, 20); }" [.cellRef 0] =
    some .wrongImportSignature

#guard rejected
    "fn peek(c: &i32) -> i32 { *c } fn test(c: &Cell<i32>) -> i32 { peek(c) }" [.cellRef 0] =
    some .wrongImportSignature

#guard rejected
    "fn put(c: &Cell<i32>) {} fn test(c: &Cell<i32>) { put(c, 20); }" [.cellRef 0] =
    some .wrongImportSignature

#guard rejected
    "fn peek<T>(c: &Cell<i32>) -> i32 { impl_get(c) } fn test(c: &Cell<i32>) -> i32 { peek(c) }"
    [.cellRef 0] = some .wrongImportSignature

#guard rejected (wrappers ++ "fn test(c: &Cell<i32>) { put(c, 20); }") [.cellRef 0]
    (bindings ++ [⟨"put", .set⟩]) = some .ambiguousImport

#guard rejected
    (wrappers ++ "fn put(c: &Cell<i32>, n: i32) {} fn test(c: &Cell<i32>) { put(c, 20); }")
    [.cellRef 0] = some .ambiguousDeclaration

end Silmaril.Languages.Rust.CellLowering
