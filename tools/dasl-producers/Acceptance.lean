module

import AcceptanceData
import Silmaril.Formats.Dasl.Json.Certificate.Elab

namespace DaslProducer.Acceptance

open Silmaril.Formats.Dasl.Json

example : Source.Document ClangAst.source .json ClangAst := ClangAst.parsed
example : Source.Document ClangLayout.source .json ClangLayout := ClangLayout.parsed
example : Source.Document ProducerSchema.source .json ProducerSchema := ProducerSchema.parsed
example : Source.Document LeanRows.source .ndjson LeanRows := LeanRows.parsed

example : Silmaril.KBytes.len ClangAst.source = 100271 := ClangAst.sourceSize
example : Silmaril.KBytes.len ClangLayout.source = 3524 := ClangLayout.sourceSize
example : Silmaril.KBytes.len ProducerSchema.source = 6518 := ProducerSchema.sourceSize
example : Silmaril.KBytes.len LeanRows.source = 631 := LeanRows.sourceSize

example : lookup ClangAst [.key "kind"] = some (.string "TranslationUnitDecl") :=
  dasl_path% ClangAst ["kind"]

example : lookup ClangAst [.key "inner", .index 8, .key "inner", .index 4, .key "inner",
    .index 0, .key "value"] = some (.string "9") :=
  dasl_path% ClangAst ["inner", 8, "inner", 4, "inner", 0, "value"]

example : lookup ClangAst [.key "inner", .index 8, .key "inner", .index 5, .key "name"] = none := by
  dasl_path ClangAst ["inner", 8, "inner", 5, "name"]

example : lookup ClangAst [.key "inner", .index 10, .key "previousDecl"] =
    lookup ClangAst [.key "inner", .index 9, .key "id"] :=
  (dasl_path% ClangAst ["inner", 10, "previousDecl"]).trans
    (dasl_path% ClangAst ["inner", 9, "id"]).symm

example : lookup ClangAst [.key "inner", .index 10, .key "type", .key "qualType"] =
    some (.string "int (const struct Packet *, unsigned int)") :=
  dasl_path% ClangAst ["inner", 10, "type", "qualType"]

example : lookup ClangAst [.key "inner", .index 10, .key "inner", .index 2, .key "inner", .index 2,
    .key "inner", .index 1, .key "inner", .index 0, .key "inner", .index 1, .key "inner", .index 0,
    .key "inner", .index 0, .key "inner", .index 1, .key "value"] = some (.string "0") := by
  dasl_path ClangAst ["inner", 10, "inner", 2, "inner", 2, "inner", 1, "inner", 0, "inner", 1,
    "inner", 0, "inner", 0, "inner", 1, "value"]

example : lookup ClangAst [.key "inner", .index 10, .key "inner", .index 2, .key "inner", .index 3,
    .key "kind"] = some (.string "ReturnStmt") :=
  dasl_path% ClangAst ["inner", 10, "inner", 2, "inner", 3, "kind"]

example : lookup ClangLayout [.key "schema"] =
    some (.string "silmaril.dasl-producers.clang-layout/1") :=
  dasl_path% ClangLayout ["schema"]
example : lookup ClangLayout [.key "provenance", .key "target"] =
    some (.string "x86_64-unknown-linux-gnu") :=
  dasl_path% ClangLayout ["provenance", "target"]
example : lookup ClangLayout [.key "records", .index 2, .key "name"] = some (.string "Packet") :=
  dasl_path% ClangLayout ["records", 2, "name"]
example : lookup ClangLayout [.key "records", .index 2, .key "sizeBytes"] = some (.i64 40) :=
  dasl_path% ClangLayout ["records", 2, "sizeBytes"]
example : lookup ClangLayout [.key "records", .index 2, .key "alignmentBytes"] = some (.i64 8) :=
  dasl_path% ClangLayout ["records", 2, "alignmentBytes"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 4, .key "name"] =
    some (.string "code") := dasl_path% ClangLayout ["records", 2, "fields", 4, "name"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 4, .key "bitOffset"] =
    some (.i64 70) := dasl_path% ClangLayout ["records", 2, "fields", 4, "bitOffset"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 4, .key "bitWidth"] =
    some (.i64 9) := dasl_path% ClangLayout ["records", 2, "fields", 4, "bitWidth"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 4, .key "line"] =
    some (.i64 38) := dasl_path% ClangLayout ["records", 2, "fields", 4, "line"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 5, .key "name"] =
    some .null := by dasl_path ClangLayout ["records", 2, "fields", 5, "name"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 5, .key "bitOffset"] =
    some (.i64 96) := dasl_path% ClangLayout ["records", 2, "fields", 5, "bitOffset"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 5, .key "bitWidth"] =
    some (.i64 0) := dasl_path% ClangLayout ["records", 2, "fields", 5, "bitWidth"]
example : lookup ClangLayout [.key "records", .index 2, .key "fields", .index 9, .key "bitWidth"] =
    some .null := dasl_path% ClangLayout ["records", 2, "fields", 9, "bitWidth"]

example : lookup ProducerSchema [.key "$schema"] =
    some (.string "https://json-schema.org/draft/2020-12/schema") :=
  dasl_path% ProducerSchema ["$schema"]
example : lookup ProducerSchema [.key "$id"] = some (.string "urn:silmaril:dasl-producers:schema:1") :=
  dasl_path% ProducerSchema ["$id"]
example : lookup ProducerSchema [.key "$defs", .key "clangLayout", .key "properties", .key "schema",
    .key "const"] = lookup ClangLayout [.key "schema"] :=
  (dasl_path% ProducerSchema ["$defs", "clangLayout", "properties", "schema", "const"]).trans
    (dasl_path% ClangLayout ["schema"]).symm
example : lookup ProducerSchema [.key "$defs", .key "layoutField", .key "properties", .key "bitWidth",
    .key "type", .index 1] = some (.string "null") :=
  dasl_path% ProducerSchema ["$defs", "layoutField", "properties", "bitWidth", "type", 1]
example : lookup ProducerSchema [.key "$defs", .key "leanHeader", .key "properties", .key "schema",
    .key "const"] = lookup LeanRows [.index 0, .key "schema"] :=
  (dasl_path% ProducerSchema ["$defs", "leanHeader", "properties", "schema", "const"]).trans
    (dasl_path% LeanRows [0, "schema"]).symm
example : lookup LeanRows [.index 0, .key "schema"] =
    some (.string "silmaril.dasl-producers.lean-ndjson/1") :=
  dasl_path% LeanRows [0, "schema"]

example : lookup LeanRows [.index 2, .key "kind"] = some (.string "definition") :=
  dasl_path% LeanRows [2, "kind"]
example : lookup LeanRows [.index 2, .key "name"] = some (.string "DaslProducer.packetMode") :=
  dasl_path% LeanRows [2, "name"]
example : lookup LeanRows [.index 2, .key "type"] = some (.string "Nat → Nat") :=
  dasl_path% LeanRows [2, "type"]
example : lookup LeanRows [.index 2, .key "value"] = some (.string "fun word => word % 8") :=
  dasl_path% LeanRows [2, "value"]
example : lookup LeanRows [.index 3, .key "kind"] = some (.string "theorem") :=
  dasl_path% LeanRows [3, "kind"]
example : lookup LeanRows [.index 3, .key "name"] = some (.string "DaslProducer.packetMode_example") :=
  dasl_path% LeanRows [3, "name"]
example : lookup LeanRows [.index 3, .key "type"] = some (.string "packetMode 13 = 5") :=
  dasl_path% LeanRows [3, "type"]
example : lookup LeanRows [.index 3, .key "typeConstants", .index 0] =
    lookup LeanRows [.index 2, .key "name"] :=
  (dasl_path% LeanRows [3, "typeConstants", 0]).trans (dasl_path% LeanRows [2, "name"]).symm
example : lookup LeanRows [.index 3, .key "value"] = some .null := dasl_path% LeanRows [3, "value"]
example : lookup LeanRows [.index 4] = none := by dasl_path LeanRows [4]

end DaslProducer.Acceptance
