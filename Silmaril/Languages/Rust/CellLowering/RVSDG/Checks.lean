module

import Silmaril.Languages.Rust.CellLowering.RVSDG.Thms
import Silmaril.Languages.Rust.CellLowering.Lower
import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.CellLowering.RVSDG.Defs
meta import Silmaril.Languages.Rust.CellLowering.Lower
meta import Silmaril.Languages.Rust.Frontend.Defs

/-! Raw source fixtures through parsing, signature checking, and numbered execution. -/

namespace Silmaril.Languages.Rust.CellLowering

open Silmaril.Semantics.Rust

private def wrappers : String :=
  "fn put(c: &Cell<i32>, n: i32) { impl_set(c, n) }\n" ++
  "fn peek(c: &Cell<i32>) -> i32 { impl_get(c) }\n" ++
  "fn read_word(w: &i32) -> i32 { *w }\n" ++
  "fn try_write(w: &i32, n: i32) { test_write(w, n) }\n"

private def bindings : List Binding :=
  [⟨"put", .set⟩, ⟨"peek", .get⟩, ⟨"read_word", .read⟩, ⟨"try_write", .sharedWrite⟩]

private def checkSource (entrySource : String) (inputs : List Value) :
    Option (Except SourceError Plan) := do
  let file ← (Frontend.parseFile (wrappers ++ entrySource)).toOption
  let entry ← file.items.getLast?
  return (lower ⟨file.items, bindings⟩ entry inputs).map Subtype.val

private def initial : RustBelt.State := ⟨[1, 0, 1], [.ordinary 19, .cell 0]⟩

private def runSource (entrySource : String) (inputs : List Value) : Option GraphResult := do
  let plan ← (← checkSource entrySource inputs).toOption
  return plan.runGraph (plan.graphInput initial)

-- Handles 0 and 2 alias the same cell. The read through 2 sees the write through 0.
#guard
  match runSource
      "fn entry(left: &Cell<i32>, right: &Cell<i32>, word: &i32) -> i32 {
         peek(right); put(left, 20); read_word(word); peek(right)
       }"
      [.cellRef 0, .cellRef 2, .sharedRef 1] with
  | some result@(observations, .ok final) =>
    observations = [.value 0, .unit, .value 19, .value 20] ∧
    final = ⟨[1, 0, 1], [.ordinary 19, .cell 20]⟩ ∧
    result.toHostResult = .ok (final, observations)
  | _ => False

-- The forbidden write faults after the get and set, before the unknown-handle get.
-- The graph result retains the two-call prefix; `toHostResult` projects to the fault alone.
#guard
  match runSource
      "fn entry(left: &Cell<i32>, word: &i32, missing: &Cell<i32>) {
         peek(left); put(left, 20); try_write(word, 21); peek(missing);
       }"
      [.cellRef 0, .sharedRef 1, .cellRef 7] with
  | some result@(observations, .error fault) =>
    observations = [.value 0, .unit] ∧
    fault = .writeThroughShared 1 ∧
    result.toHostResult = .error (.writeThroughShared 1)
  | _ => False

-- A syntactically valid call with an ordinary handle is rejected at its call span.
#guard
  match checkSource "fn entry(w: &i32) { put(w, 20); }" [.sharedRef 1] with
  | some (.error diagnostic) => diagnostic = ⟨⟨202, 212⟩, .wrongArgumentType⟩
  | _ => False

end Silmaril.Languages.Rust.CellLowering
