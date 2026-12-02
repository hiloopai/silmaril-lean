module

public import Silmaril.Formats.Dasl.Json.Source.Thms
public import Silmaril.Formats.Dasl.Json.Certificate.Thms
meta import Silmaril.Formats.Dasl.Json.Elab

namespace DaslProducer.Acceptance

dasl_json ClangAst from_file "fixtures/clang-ast.json"
  paths [rootKind = ["kind"],
    codeWidth = ["inner", 8, "inner", 4, "inner", 0, "value"],
    unnamedName = ["inner", 8, "inner", 5, "name"],
    prototypeId = ["inner", 9, "id"],
    previousDecl = ["inner", 10, "previousDecl"],
    functionType = ["inner", 10, "type", "qualType"],
    dataSubscript = ["inner", 10, "inner", 2, "inner", 2, "inner", 1, "inner", 0, "inner", 1,
      "inner", 0, "inner", 0, "inner", 1, "value"],
    returnKind = ["inner", 10, "inner", 2, "inner", 3, "kind"]]

dasl_json ClangLayout from_file "fixtures/clang-layout.json"
  paths [profile = ["schema"],
    target = ["provenance", "target"],
    packetName = ["records", 2, "name"],
    size = ["records", 2, "sizeBytes"],
    alignment = ["records", 2, "alignmentBytes"],
    codeName = ["records", 2, "fields", 4, "name"],
    codeOffset = ["records", 2, "fields", 4, "bitOffset"],
    codeWidth = ["records", 2, "fields", 4, "bitWidth"],
    codeLine = ["records", 2, "fields", 4, "line"],
    separatorName = ["records", 2, "fields", 5, "name"],
    separatorOffset = ["records", 2, "fields", 5, "bitOffset"],
    separatorWidth = ["records", 2, "fields", 5, "bitWidth"],
    ordinaryWidth = ["records", 2, "fields", 9, "bitWidth"]]

dasl_json ProducerSchema from_file "schema-v1.json"
  paths [dialect = ["$schema"],
    id = ["$id"],
    layoutProfile = ["$defs", "clangLayout", "properties", "schema", "const"],
    nullableWidth = ["$defs", "layoutField", "properties", "bitWidth", "type", 1],
    leanProfile = ["$defs", "leanHeader", "properties", "schema", "const"]]

dasl_json LeanRows from_file "fixtures/lean.ndjson" as_ndjson
  paths [profile = [0, "schema"],
    definitionKind = [2, "kind"],
    definitionName = [2, "name"],
    definitionType = [2, "type"],
    definitionValue = [2, "value"],
    theoremKind = [3, "kind"],
    theoremName = [3, "name"],
    theoremType = [3, "type"],
    theoremConstant = [3, "typeConstants", 0],
    theoremValue = [3, "value"],
    missingRow = [4]]

end DaslProducer.Acceptance
