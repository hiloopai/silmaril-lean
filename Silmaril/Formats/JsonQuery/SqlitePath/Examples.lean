module

public import Silmaril.Formats.JsonQuery.SqlitePath.Thms
meta import Silmaril.Formats.JsonQuery.SqlitePath.Defs

/-!
# Checked examples for `Silmaril.Formats.JsonQuery.SqlitePath`

Demonstrates SQLite 3.54.1 JSON path queries alongside RFC 6901 and `jq` 1.8.1
over RFC 8259 bytes, including:
* Four-way agreement on unique-key paths (including end-relative `$[#-1]` ↔ `.[-1]`).
* Three-way duplicate-key divergence (`{"k":1,"k":2}`): SQLite first-match (`1`),
  RFC 6901 duplicate error, `jq` last-wins (`2`).
* Stage separation (malformed bytes vs. absent target vs. present JSON `null`).
* `[#]` and `[#-0]` read absence vs. `pathToJqExpr?` rejection.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.SqlitePath.Examples

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.SqlitePath

private def sampleBytes : Bytes :=
  ⟨"{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}".toUTF8⟩

private def dupBytes : Bytes :=
  ⟨"{\"k\":1,\"k\":2}".toUTF8⟩

private def badJsonBytes : Bytes :=
  ⟨"{\"unterminated\":".toUTF8⟩

private def wireNum (n : Nat) : JsonWire.Ast JsonWire.Decimal :=
  .scalar (some (.number ⟨false, n, 0⟩))

/-! ## 1. Agreement on unique-key and end-relative paths -/

example : queryOnWireBytes sampleBytes [.quotedLabel "a/b", .index 2] =
    .ok (some (wireNum 30)) := by cbv

example : queryOnWireBytes sampleBytes [.quotedLabel "a/b", .fromEnd 1] =
    .ok (some (wireNum 30)) := by cbv

example : queryPointerStrOnWireBytes sampleBytes "/a~1b/2" =
    .ok (wireNum 30) := by cbv

#guard match queryJqOnWireBytes ".\"a/b\"[-1]" sampleBytes with
  | .ok { outputs := [.scalar (some (.number d))], error? := none } => d == ⟨false, 30, 0⟩
  | _ => false

/-! ## 2. Three-way duplicate-key divergence on `{"k": 1, "k": 2}` -/

/-- SQLite JSON path: first-match selects `1`. -/
example : queryOnWireBytes dupBytes [.bareLabel "k"] =
    .ok (some (wireNum 1)) := by cbv

/-- RFC 6901 JSON Pointer: rejects duplicate matching member name. -/
example : queryPointerStrOnWireBytes dupBytes "/k" =
    .error (.resolve (.duplicateMember 0 "k" 2)) := by cbv

-- `jq`: last-wins selects `2`.
#guard match queryJqOnWireBytes ".k" dupBytes with
  | .ok { outputs := [.scalar (some (.number d))], error? := none } => d == ⟨false, 2, 0⟩
  | _ => false

/-! ## 3. Stage separation and `[#]` / `[#-0]` reads -/

example : queryOnWireBytes badJsonBytes [.bareLabel "z"] =
    .error .invalidRfc8259Bytes := by cbv

example : queryOnWireBytes sampleBytes [.bareLabel "empty"] =
    .ok (some (.scalar none)) := by cbv

example : queryOnWireBytes sampleBytes [.bareLabel "missing"] =
    .ok none := by cbv

example : queryOnWireBytes sampleBytes [.quotedLabel "a/b", .append] =
    .ok none := by cbv

example : queryOnWireBytes sampleBytes [.quotedLabel "a/b", .fromEnd 0] =
    .ok none := by cbv

example : pathToJqExpr? [.quotedLabel "a/b", .append] = none := rfl
example : pathToJqExpr? [.quotedLabel "a/b", .fromEnd 0] = none := rfl

end Silmaril.Formats.JsonQuery.SqlitePath.Examples
