module

public import Silmaril.Formats.JsonQuery.Adapters.Thms
meta import Silmaril.Formats.JsonQuery.Adapters.Defs

/-!
# Checked Examples for `Silmaril.Formats.JsonQuery.Adapters`

Exercises:
1. Joint observation separation (`decodeFailed` vs `ok .missing` vs `ok (.found (.scalar none))`
   vs `ok (.lookupError (.duplicateKey ...))`) on concrete RFC 8259 JSON and SQLite 3.54.1 JSONB
   byte vectors.
2. Canonical JSONB header normalization via `reencodeStrictJsonbHom` on distinct wire blobs
   (`nonMinFiveJsonb ≠ canonFiveJsonb`).
3. Unconditional strict JSONB → RFC 8259 JSON text commutation via `jsonbToRfcTextHom`.
4. Restricted-carrier RFC 8259 JSON text → strict SQLite JSONB commutation via
   `boundedTextToJsonbHom` and `BoundedRfcTextBytes`.
5. `JsonVariant` isomorphism `wireToRfcTreeVariantIso` and `formatGraph_onBytes`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Adapters.Examples

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.Adapters

private def wireNum (n : Nat) : WireAst :=
  .scalar (some (.number ⟨false, n, 0⟩))

/-- Valid RFC 8259 JSON text with a present JSON `null` member `"empty"`. -/
private def sampleJsonBytes : Bytes :=
  ⟨"{\"empty\":null,\"items\":[10,20,30]}".toUTF8⟩

/-- Invalid RFC 8259 JSON text (truncated object). -/
private def invalidJsonBytes : Bytes :=
  ⟨"{\"empty\":".toUTF8⟩

/-- Valid RFC 8259 JSON text with duplicate object key `"b"`. -/
private def dupJsonBytes : Bytes :=
  ⟨"{\"b\":2,\"b\":3}".toUTF8⟩

/-- Raw SQLite 3.54.1 JSONB for `[1,2,3]`. -/
private def arrJsonbBytes : Bytes :=
  Bytes.ofList [0x6b, 0x13, 0x31, 0x13, 0x32, 0x13, 0x33]

/-- Non-minimal SQLite 3.54.1 JSONB for `5` (`u8` header `0xc3 0x01 0x35`) vs canonical (`0x13 0x35`). -/
private def nonMinFiveJsonb : Bytes := Bytes.ofList [0xc3, 0x01, 0x35]
private def canonFiveJsonb : Bytes := Bytes.ofList [0x13, 0x35]

/-- SQLite JSON5 `JSONB_INT5` (`0x10`) blob: valid JSONB wire encoding, rejected by strict RFC 8259 projection. -/
private def json5HexJsonb : Bytes := Bytes.ofList [0x44, 0x30, 0x78, 0x31, 0x30]

/-! ## 1. Joint observation separation (decoder failure ≠ missing ≠ JSON `null` ≠ lookupError) -/

/-- Malformed JSON text produces `ByteObs.decodeFailed` (`none` at `Option WirePathObs`). -/
example : observeRfcText invalidJsonBytes [.absolute (.key "empty")] = .decodeFailed := by cbv

/-- Missing key `"absent"` on valid JSON produces `ByteObs.ok .missing`. -/
example : observeRfcText sampleJsonBytes [.absolute (.key "absent")] = .ok .missing := by cbv

/-- Present JSON `null` at `"empty"` produces `ByteObs.ok (.found (.scalar none))`. -/
example : observeRfcText sampleJsonBytes [.absolute (.key "empty")] =
    .ok (.found (.scalar none)) := by cbv

/-- Duplicate key `"b"` under strict singular `ReadPath` lookup produces `lookupError`. -/
example : observeRfcText dupJsonBytes [.absolute (.key "b")] =
    .ok (.lookupError (.duplicateKey "b")) := by cbv

/-- End-relative read path `$.items[#-1]` resolves to `30`. -/
example : observeRfcText sampleJsonBytes
    [.absolute (.key "items"), .fromEnd ⟨1, Nat.zero_lt_one⟩] =
    .ok (.found (wireNum 30)) := by cbv

/-- SQLite JSON5 `JSONB_INT5` blob is rejected by strict RFC 8259 JSONB projection (`decodeFailed`). -/
example : observeStrictJsonb json5HexJsonb [] = .decodeFailed := by cbv

/-! ## 2. Canonical JSONB header normalization (`reencodeStrictJsonbHom`) -/

example : nonMinFiveJsonb ≠ canonFiveJsonb := by decide

example : reencodeStrictJsonbHom.onBytes nonMinFiveJsonb = canonFiveJsonb := by cbv

example (q : JsonPathProfile.ReadPath) :
    strictJsonbFormat.query (reencodeStrictJsonbHom.onBytes nonMinFiveJsonb) q =
      strictJsonbFormat.query nonMinFiveJsonb q :=
  JsonFormat.Hom.query_onBytes reencodeStrictJsonbHom nonMinFiveJsonb q

/-! ## 3. Unconditional strict JSONB → RFC 8259 JSON text (`jsonbToRfcTextHom`) -/

example (q : JsonPathProfile.ReadPath) :
    rfcTextFormat.query (jsonbToRfcTextHom.onBytes arrJsonbBytes) q =
      strictJsonbFormat.query arrJsonbBytes q :=
  JsonFormat.Hom.query_onBytes jsonbToRfcTextHom arrJsonbBytes q

example : rfcTextFormat.query (jsonbToRfcTextHom.onBytes arrJsonbBytes)
    [.fromEnd ⟨1, Nat.zero_lt_one⟩] = some (.found (wireNum 3)) :=
  (JsonFormat.Hom.query_onBytes jsonbToRfcTextHom arrJsonbBytes _).trans (by cbv)

/-! ## 4. Restricted-carrier RFC 8259 JSON text → strict SQLite JSONB (`boundedTextToJsonbHom`) -/

/-- Witness that `sampleJsonBytes` parses to an AST within SQLite 3.54.1 depth and size bounds. -/
private def sampleBoundedBytes : BoundedRfcTextBytes where
  bytes := sampleJsonBytes
  fits := by
    intro a h
    have hparse : JsonWire.parse? sampleJsonBytes =
        some (.map (.objCons (JsonWire.stringUnits "empty") (.scalar none)
          (.objCons (JsonWire.stringUnits "items")
            (.list (.cons (wireNum 10) (.cons (wireNum 20) (.cons (wireNum 30) .nil))))
            .objNil))) := by cbv
    rw [hparse] at h
    cases h
    exact ⟨of_decide_eq_true (by cbv), of_decide_eq_true (by cbv)⟩

example (q : JsonPathProfile.ReadPath) :
    strictJsonbFormat.query (boundedTextToJsonbHom.onBytes sampleBoundedBytes) q =
      boundedRfcTextFormat.query sampleBoundedBytes q :=
  JsonFormat.Hom.query_onBytes boundedTextToJsonbHom sampleBoundedBytes q

example (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    formatGraph strictJsonbFormat (boundedTextToJsonbHom.onBytes sampleBoundedBytes) q o ↔
      formatGraph rfcTextFormat sampleJsonBytes q o :=
  formatGraph_onBytes boundedTextToJsonbHom sampleBoundedBytes q o

/-! ## 5. `JsonVariant` isomorphism (`WireAst` ↔ `Json.Tree.Rfc`) -/

example (a : WireAst) (q : JsonPathProfile.ReadPath) :
    rfcTreeReadPathVariant.denote (wireToRfcTreeVariantIso.hom.onAst a) q =
      wireReadPathVariant.denote a q :=
  wireToRfcTreeVariantIso.hom.denote_onAst a q

/-! ## 6. `Interpreter.RelInterp` lattice bridge & `JqPathSupport` finite-support diagrams -/

example : rfcTextRel.Functional ∧ strictJsonbRel.Functional :=
  ⟨formatToRel_functional rfcTextFormat, formatToRel_functional strictJsonbFormat⟩

example (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbRel (boundedTextToJsonb sampleBoundedBytes) q o ↔
      rfcTextRel sampleJsonBytes q o :=
  formatToRel_onBytes boundedTextToJsonbHom sampleBoundedBytes q o

/-- A finite-support `JqPathSupport.Prog` reading `$.items[0]` and `$.items[#-1]` in order
(with a repeat of `$.items[0]`). Output order and repeats belong to the program, not the support set. -/
private def sampleJqProg : JqPathSupport.Prog :=
  .comma (.read [.absolute (.key "items"), .absolute (.index 0)])
    (.comma (.read [.absolute (.key "items"), .fromEnd ⟨1, Nat.zero_lt_one⟩])
      (.read [.absolute (.key "items"), .absolute (.index 0)]))

example :
    (JqPathSupport.liftFormat strictJsonbObsFormat).query
      (boundedTextToJsonb sampleBoundedBytes) sampleJqProg =
    (JqPathSupport.liftFormat boundedRfcTextObsFormat).query sampleBoundedBytes sampleJqProg :=
  jq_boundedTextToJsonb_query sampleBoundedBytes sampleJqProg

example :
    (JqPathSupport.liftFormat rfcTextObsFormat).query
      (jsonbToRfcText arrJsonbBytes)
      (.comma (.read [.fromEnd ⟨1, Nat.zero_lt_one⟩]) (.read [.absolute (.index 0)])) =
    (JqPathSupport.liftFormat strictJsonbObsFormat).query
      arrJsonbBytes
      (.comma (.read [.fromEnd ⟨1, Nat.zero_lt_one⟩]) (.read [.absolute (.index 0)])) :=
  jq_jsonbToRfcText_query arrJsonbBytes _

/-- Object projection reading both a number (`$.items[0]`) and a present JSON `null` (`$.empty`).
Present `null` satisfies `AllReach`, so both formats agree with `Jq.eval`. -/
private def sampleProjectProg : JqPathSupport.Prog :=
  .project [("first", [.absolute (.key "items"), .absolute (.index 0)]),
            ("empty", [.absolute (.key "empty")])]

example :
    (JqPathSupport.liftFormat strictJsonbObsFormat).query
      (boundedTextToJsonb sampleBoundedBytes) sampleProjectProg =
    (JqPathSupport.liftFormat boundedRfcTextObsFormat).query sampleBoundedBytes sampleProjectProg :=
  jq_boundedTextToJsonb_query sampleBoundedBytes sampleProjectProg

/-- Outside `AllReach`, strict path observations keep missing keys (`.miss`) and duplicate keys
(`.invalid`) distinct rather than conflating them with `jq`'s `null` / last-wins behavior. -/
example :
    (JqPathSupport.liftFormat rfcTextObsFormat).query sampleJsonBytes
      (.read [.absolute (.key "absent")]) =
    some (.error (.miss [.absolute (.key "absent")])) := by cbv

example :
    (JqPathSupport.liftFormat rfcTextObsFormat).query dupJsonBytes
      (.read [.absolute (.key "b")]) =
    some (.error (.invalid [.absolute (.key "b")] (.duplicateKey "b"))) := by cbv

end Silmaril.Formats.JsonQuery.Adapters.Examples
