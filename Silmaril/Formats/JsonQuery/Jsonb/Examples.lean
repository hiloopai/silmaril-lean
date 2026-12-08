module

public import Silmaril.Formats.JsonQuery.Jsonb.Thms
meta import Silmaril.Formats.JsonQuery.Jsonb.Defs

/-!
# Checked end-to-end examples for `Silmaril.Formats.JsonQuery.Jsonb`

Exercises RFC 6901 JSON Pointer, SQLite 3.54.1 JSON path (strict string parser +
typed AST), and `jq` 1.8.1 core over raw SQLite 3.54.1 JSONB byte vectors and
RFC 8259 JSON text bytes.

Every raw JSONB byte vector below matches `hex(jsonb(...))` in the vendored
SQLite 3.54.1 amalgamation (`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Jsonb.Examples

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.Jsonb

private def wireNum (n : Nat) : JsonWire.Ast JsonWire.Decimal :=
  .scalar (some (.number ⟨false, n, 0⟩))

/-- Raw SQLite 3.54.1 JSONB for `{"b":2,"a":1,"b":3}` (preserves order + duplicate `"b"`). -/
private def dupJsonbBytes : Bytes :=
  Bytes.ofList [0xcc, 0x0c, 0x17, 0x62, 0x13, 0x32, 0x17, 0x61, 0x13, 0x31, 0x17, 0x62, 0x13, 0x33]

/-- Raw SQLite 3.54.1 JSONB for `[1,2,3]`. -/
private def arrJsonbBytes : Bytes :=
  Bytes.ofList [0x6b, 0x13, 0x31, 0x13, 0x32, 0x13, 0x33]

/-- Non-minimal SQLite 3.54.1 JSONB for `5` (`u8` header `0xc3 0x01 0x35`) vs canonical (`0x13 0x35`). -/
private def nonMinFiveJsonb : Bytes := Bytes.ofList [0xc3, 0x01, 0x35]
private def canonFiveJsonb : Bytes := Bytes.ofList [0x13, 0x35]

/-- Valid RFC 8259 JSON text encoded to canonical JSONB via `encodeWireAstToJsonb`. -/
private def sampleJsonBytes : Bytes :=
  ⟨"{\"z\":1,\"a/b\":[10,20,30],\"empty\":null}".toUTF8⟩

/-! ## 1. Querying raw SQLite 3.54.1 JSONB blobs across all three query languages -/

example : queryPointerStrOnJsonbBytes arrJsonbBytes "/2" = .ok (wireNum 3) := by cbv

example : querySqlitePathStrOnJsonbBytes arrJsonbBytes "$[#-1]" = .ok (some (wireNum 3)) := by cbv

#guard match queryJqOnJsonbBytes ".[-1]" arrJsonbBytes with
  | .ok { outputs := [.scalar (some (.number d))], error? := none } => d == ⟨false, 3, 0⟩
  | _ => false

/-! ## 2. Non-minimal vs. canonical JSONB query invariance (distinct bytes, identical results) -/

example : nonMinFiveJsonb ≠ canonFiveJsonb := by decide

example : queryPointerStrOnJsonbBytes nonMinFiveJsonb "" =
    queryPointerStrOnJsonbBytes canonFiveJsonb "" := by cbv

example : querySqlitePathStrOnJsonbBytes nonMinFiveJsonb "$" =
    querySqlitePathStrOnJsonbBytes canonFiveJsonb "$" := by cbv

/-! ## 3. Three-way duplicate-key divergence on raw SQLite 3.54.1 JSONB `{"b":2,"a":1,"b":3}` -/

/-- SQLite JSON path: first-match selects `2`. -/
example : querySqlitePathStrOnJsonbBytes dupJsonbBytes "$.b" = .ok (some (wireNum 2)) := by cbv

/-- RFC 6901 JSON Pointer: rejects duplicate matching member `"b"`. -/
example : queryPointerStrOnJsonbBytes dupJsonbBytes "/b" =
    .error (.resolve (.duplicateMember 0 "b" 2)) := by cbv

-- `jq`: last-wins selects `3`, and `keys_unsorted` preserves insertion order `["b", "a"]`.
#guard match queryJqOnJsonbBytes ".b" dupJsonbBytes with
  | .ok { outputs := [.scalar (some (.number d))], error? := none } => d == ⟨false, 3, 0⟩
  | _ => false

#guard match queryJqOnJsonbBytes "keys_unsorted" dupJsonbBytes with
  | .ok { outputs := [.list xs], error? := none } =>
    xs.toList.filterMap JsonWire.getString? == ["b", "a"]
  | _ => false

/-! ## 4. Stage separation on JSONB: malformed wire vs. non-RFC JSON5/UTF-8 vs. malformed query -/

/-- Reserved JSONB tag `0x0d` fails at wire decode stage. -/
example : querySqlitePathStrOnJsonbBytes (Bytes.ofList [0x0d]) "$" =
    .error (.doc (.decode (.reservedTag 13 0))) := by cbv

/-- JSON5 `JSONB_INT5` (`0x1a`) decodes as JSONB wire but is rejected at RFC 8259 conversion. -/
example : querySqlitePathStrOnJsonbBytes (Bytes.ofList [0x44, 0x30, 0x78, 0x31, 0x61]) "$" =
    .error (.doc (.convert (.unsupportedJson5Int (Bytes.ofList [0x30, 0x78, 0x31, 0x61])))) := by cbv

/-- Leading-zero `JSONB_INT` (`"00"`, accepted by SQLite 3.54.1) is diagnosed at RFC 8259 conversion. -/
example : querySqlitePathStrOnJsonbBytes (Bytes.ofList [0x23, 0x30, 0x30]) "$" =
    .error (.doc (.convert (.invalidJsonNumber (Bytes.ofList [0x30, 0x30])))) := by cbv

/-- Non-UTF-8 `JSONB_TEXTRAW` (`0xff 0xfe`) is diagnosed as invalid UTF-8 at conversion. -/
example :
    (match querySqlitePathStrOnJsonbBytes (Bytes.ofList [0x2a, 0xff, 0xfe]) "$" with
    | .error (.doc (.convert (.invalidUtf8 _))) => true
    | _ => false) = true := by cbv

/-- Malformed SQLite JSON path on valid JSONB fails at query stage. -/
example : querySqlitePathStrOnJsonbBytes arrJsonbBytes "$[bad]" =
    .error (.query (.invalidArrayIndex 2)) := by cbv

/-- Malformed RFC 6901 pointer on valid JSONB fails at query stage. -/
example : queryPointerStrOnJsonbBytes arrJsonbBytes "0" =
    .error (.query (.plain (.missingLeadingSlash '0'))) := by cbv

-- Unsupported `jq` construct on valid JSONB fails at query stage.
#guard match queryJqOnJsonbBytes "$__loc__" arrJsonbBytes with
  | .error (.query (.unsupported "$__loc__")) => true
  | _ => false

/-! ## 5. End-to-end JSON → JSONB encode → query correspondence -/

#guard match JsonWire.parse? sampleJsonBytes with
  | some ast =>
    let jb := encodeWireAstToJsonb ast
    match queryPointerStrOnJsonbBytes jb "/a~1b/2",
          querySqlitePathStrOnJsonbBytes jb "$.\"a/b\"[#-1]",
          queryJqOnJsonbBytes ".\"a/b\"[-1]" jb with
    | .ok (.scalar (some (.number d1))),
      .ok (some (.scalar (some (.number d2)))),
      .ok { outputs := [.scalar (some (.number d3))], error? := none } =>
      d1 == ⟨false, 30, 0⟩ && d2 == ⟨false, 30, 0⟩ && d3 == ⟨false, 30, 0⟩
    | _, _, _ => false
  | none => false

-- Present JSON `null` vs. missing key preserved across JSON → JSONB encode → query.
#guard match JsonWire.parse? sampleJsonBytes with
  | some ast =>
    let jb := encodeWireAstToJsonb ast
    match querySqlitePathStrOnJsonbBytes jb "$.empty",
          querySqlitePathStrOnJsonbBytes jb "$.missing",
          queryPointerStrOnJsonbBytes jb "/empty",
          queryPointerStrOnJsonbBytes jb "/missing" with
    | .ok (some (.scalar none)),
      .ok none,
      .ok (.scalar none),
      .error (.resolve (.missingMember 0 "missing")) => true
    | _, _, _, _ => false
  | none => false

/-! ## 6. Staged `Json.Tree.Rfc` JSONB projection: decode vs. projection vs. query vs. miss vs. null -/

/-- Wire decode failure (`reservedTag 13`) is distinct from `toJsonTree?` projection failure. -/
example : querySqlitePathStrOnJsonbBytesRfc (Bytes.ofList [0x0d]) "$" =
    .error (.doc (.decode (.reservedTag 13 0))) := by cbv

/-- JSON5 `JSONB_INT5` (`0x1a`) decodes as JSONB wire but fails `toJsonTree?` projection. -/
example : querySqlitePathStrOnJsonbBytesRfc (Bytes.ofList [0x44, 0x30, 0x78, 0x31, 0x61]) "$" =
    .error (.doc .projectionFailed) := by cbv

/-- Malformed SQLite path fails at query stage on valid JSONB. -/
example : querySqlitePathStrOnJsonbBytesRfc arrJsonbBytes "$[bad]" =
    .error (.query (.invalidArrayIndex 2)) := by cbv

/-- Miss (`none`) vs. present JSON `null` (`some (.scalar none)`) stay distinct. -/
example : querySqlitePathStrOnJsonbBytesRfc (Bytes.ofList [0x00]) "$" =
    .ok (some (.scalar none)) := by cbv

example : querySqlitePathStrOnJsonbBytesRfc arrJsonbBytes "$[9]" =
    .ok none := by cbv

end Silmaril.Formats.JsonQuery.Jsonb.Examples
