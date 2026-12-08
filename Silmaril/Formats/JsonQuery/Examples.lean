module

public import Silmaril.Formats.JsonQuery.Thms

/-!
# Checked examples for `Silmaril.Formats.JsonQuery`

Exercises RFC 6901, `jq` 1.8.1 core, and `JsonPathProfile` singular queries over
typed carriers and raw RFC 8259 bytes, including stage-separation checks and
semantic-divergence witnesses (duplicate keys, present `null` vs. absence,
object-vs-array `"0"`, and object key order).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Examples

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

private def sampleBytes : Bytes :=
  ⟨"{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}".toUTF8⟩

private def dupBytes : Bytes :=
  ⟨"{\"k\":1,\"k\":2}".toUTF8⟩

private def zeroKeyBytes : Bytes :=
  ⟨"{\"0\":42}".toUTF8⟩

private def badJsonBytes : Bytes :=
  ⟨"{\"unterminated\":".toUTF8⟩

private def wireNum (n : Nat) : JsonWire.Ast JsonWire.Decimal :=
  .scalar (some (.number ⟨false, n, 0⟩))

private def rfcNum (n : Nat) : Json.Tree.Rfc :=
  .scalar (some (.number ⟨false, n, 0⟩))

/-! ## 1. Successful queries across RFC 6901, `jq`, and singular paths -/

example : queryPointerStrOnWireBytes sampleBytes "/a~1b/2" = .ok (wireNum 30) := by cbv
example : queryPointerStrOnRfcBytes sampleBytes "/a~1b/2" = .ok (rfcNum 30) := by cbv

example : queryJqOnWireBytes ".\"a/b\"[-1]" sampleBytes =
    .ok (Jq.Outcome.pure (wireNum 30)) := by cbv

example : queryJqOnRfcBytes ".\"a/b\"[-1]" sampleBytes =
    .ok (Jq.Outcome.pure (rfcNum 30)) := by cbv

example : querySqliteSingularOnWireBytes sampleBytes
    [.quotedLabel "a/b", .fromEnd 1] = .ok (some (wireNum 30)) := by cbv

example : queryRfc9535SingularOnWireBytes sampleBytes
    [.child [.name "a/b"], .child [.index (-1)]] = .ok (some (wireNum 30)) := by cbv

/-! ## 2. Stage separation: malformed bytes vs malformed query vs runtime error -/

example : queryPointerStrOnWireBytes badJsonBytes "/z" =
    .error (.doc .invalidRfc8259Bytes) := by cbv

example : queryJqOnWireBytes ".z" badJsonBytes =
    .error (.doc .invalidRfc8259Bytes) := by cbv

example : queryPointerStrOnWireBytes sampleBytes "z" =
    .error (.query (.plain (.missingLeadingSlash 'z'))) := by cbv

example : queryJqOnWireBytes "1 / 2" sampleBytes =
    .error (.query (.unsupported "division operator (/)")) := by cbv

/-- `jq` runtime errors remain inside `.ok outcome`, preserving outputs emitted
before the error. -/
example :
    (match queryJqOnLeanJsonStr ".z, .z.bad" "{\"z\":1}" with
    | .ok out => out.outputs == [.num 1] && out.error?.isSome
    | .error _ => false) = true := by cbv

/-! ## 3. Meaningful semantic distinctions across query languages and carriers -/

/-- Duplicate keys: RFC 6901 and `JsonPathProfile` reject duplicates; `jq` is last-wins. -/
example : queryPointerStrOnWireBytes dupBytes "/k" =
    .error (.resolve (.duplicateMember 0 "k" 2)) := by cbv

example : querySqliteSingularOnWireBytes dupBytes [.bareLabel "k"] =
    .error (.lookup (.duplicateKey "k")) := by cbv

example : queryJqOnWireBytes ".k" dupBytes =
    .ok (Jq.Outcome.pure (wireNum 2)) := by cbv

/-- Present JSON `null` vs. missing key: RFC 6901 and `JsonPathProfile` distinguish them;
`jq` yields `null` for both. -/
example : queryPointerStrOnWireBytes sampleBytes "/empty" =
    .ok (.scalar none) := by cbv

example : queryPointerStrOnWireBytes sampleBytes "/missing" =
    .error (.resolve (.missingMember 0 "missing")) := by cbv

example : querySqliteSingularOnWireBytes sampleBytes [.bareLabel "empty"] =
    .ok (some (.scalar none)) := by cbv

example : querySqliteSingularOnWireBytes sampleBytes [.bareLabel "missing"] =
    .ok none := by cbv

example : queryJqOnWireBytes ".empty, .missing" sampleBytes =
    .ok (Jq.Outcome.ok [.scalar none, .scalar none]) := by cbv

/-- Object key `"0"` vs. array index `0`: RFC 6901 `"/0"` dispatches by container kind,
while `jq` `.[0]` requires an array and fails on an object. -/
example : queryPointerStrOnWireBytes zeroKeyBytes "/0" = .ok (wireNum 42) := by cbv

example : queryJqOnWireBytes ".[\"0\"]" zeroKeyBytes =
    .ok (Jq.Outcome.pure (wireNum 42)) := by cbv

example :
    (match queryJqOnWireBytes ".[0]" zeroKeyBytes with
    | .ok out => out.outputs.isEmpty && out.error?.isSome
    | .error _ => false) = true := by cbv

/-- Object key order: `JsonWire.Ast` / `Json.Tree.Rfc` preserve insertion order
(`["z", "a/b", "empty"]`), while `Lean.Json` stores keys in sorted `Ord String` order
(`["a/b", "empty", "z"]`). -/
example :
    queryJqOnLeanJsonStr "keys_unsorted" "{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}" =
      .ok (Jq.Outcome.pure (.arr #[.str "a/b", .str "empty", .str "z"])) := by cbv

example :
    queryJqOnWireBytes "keys_unsorted" sampleBytes =
      .ok (Jq.Outcome.pure (.list (.cons (.scalar (some (.string (JsonWire.stringUnits "z"))))
        (.cons (.scalar (some (.string (JsonWire.stringUnits "a/b"))))
          (.cons (.scalar (some (.string (JsonWire.stringUnits "empty")))) .nil))))) := by cbv

end Silmaril.Formats.JsonQuery.Examples
