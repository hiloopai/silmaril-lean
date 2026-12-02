"""Check fixture regeneration, schemas, provenance and representative facts."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from jsonschema import Draft202012Validator

from layout import convert
from produce import HERE, CLANG, SIMPLE, TAGS, command, identity, stable_ast

FIXTURES = HERE / "fixtures"


def read_json(path):
    return json.loads(path.read_bytes())


def generate(recipe, out, *options):
    subprocess.run([sys.executable, HERE / "produce.py", recipe, out, *options], check=True)


def validate_fixtures(directory, validator):
    manifest = read_json(directory / "manifest.json")
    ast = read_json(directory / "clang-ast.json")
    layout = read_json(directory / "clang-layout.json")
    lean = [json.loads(line) for line in (directory / "lean.ndjson").read_bytes().splitlines()]
    for value in [manifest, ast, layout, *lean]:
        validator.validate(value)

    for entry in manifest["artifacts"]:
        assert entry["file"] == identity(directory / entry["file"]["path"])
        if "source" in entry:
            assert entry["source"] == identity(HERE / entry["source"]["path"])
    provenance = layout["provenance"]
    assert provenance["source"] == identity(HERE / "packet.c")
    assert provenance["dump"] == identity(directory / "clang-layout.txt")
    assert provenance["target"] == "x86_64-unknown-linux-gnu"

    assert ast["inner"][8]["name"] == "Packet"
    prototype, function = ast["inner"][9:11]
    assert function["name"] == "packet_score"
    assert function["previousDecl"] == prototype["id"]
    assert function["type"]["qualType"] == "int (const struct Packet *, unsigned int)"
    body = function["inner"][2]
    assert body["kind"] == "CompoundStmt"
    assert [node["kind"] for node in body["inner"]] == ["DeclStmt", "ForStmt", "IfStmt", "ReturnStmt"]
    late_literal = body
    for index in (2, 1, 0, 1, 0, 0, 1):
        late_literal = late_literal["inner"][index]
    assert late_literal["kind"] == "IntegerLiteral" and late_literal["value"] == "0"

    assert [(r["name"], r["sizeBytes"], r["alignmentBytes"]) for r in layout["records"]] == [
        ("PacketHeader", 8, 4), ("PacketPayload", 4, 4), ("Packet", 40, 8)]
    fields = layout["records"][2]["fields"]
    assert [(f["name"], f["bitOffset"], f["bitWidth"]) for f in fields] == [
        ("header", 0, None), ("mode", 64, 3), ("urgent", 67, 1), (None, 68, 2),
        ("code", 70, 9), (None, 96, 0), ("payload", 96, None), ("data", 128, None),
        ("stamp", 192, None), ("samples", 256, None)]
    raw = (directory / "clang-layout.txt").read_text(encoding="utf-8")
    assert raw.splitlines()[fields[4]["line"] - 1].split() == [
        "8:6-14", "|", "unsigned", "int", "code"]

    header, inductive, definition, theorem = lean
    assert header["row"] == "header"
    assert (inductive["name"], inductive["kind"]) == ("DaslProducer.PacketKind", "inductive")
    assert (definition["name"], definition["kind"]) == ("DaslProducer.packetMode", "definition")
    assert definition["type"] == "Nat → Nat" and definition["value"] == "fun word => word % 8"
    assert (theorem["name"], theorem["kind"]) == ("DaslProducer.packetMode_example", "theorem")
    assert theorem["type"] == "packetMode 13 = 5"
    assert definition["name"] in theorem["typeConstants"]

    return manifest, ast, raw, provenance


def check_conversion_rejections(ast, raw, provenance):
    simple = command(CLANG + SIMPLE + ["packet.c"])
    for altered, error in [
        (raw.replace("8:6-14", "8:6-13"), "width disagrees"),
        (raw.replace("16 |   const unsigned char * data", "17 |   const unsigned char * data"),
         "layouts disagree"),
        (raw.replace("unsigned char tag", "unsigned char <anonymous>"), "unsupported field spelling"),
    ]:
        assert altered != raw
        try:
            convert(altered, simple, ast, provenance, TAGS)
        except ValueError as problem:
            assert error in str(problem), problem
        else:
            raise AssertionError(f"converter accepted mutated dump, expected {error!r}")


def check_large(tmp):
    first, second = tmp / "large-a", tmp / "large-b"
    for directory in (first, second):
        generate("ast", directory, "--copies", "512", "--stable-ids")
    for file in ("packet-many.c", "clang-ast-stable.json"):
        assert identity(first / file) == identity(second / file)

    ast_path = first / "clang-ast.json"
    native = read_json(ast_path)
    assert len(native["inner"]) == 5 + 6 * 512
    prototype, last = native["inner"][-2:]
    assert last["name"] == "packet_score_0511" and last["previousDecl"] == prototype["id"]
    assert last["inner"][2]["inner"][-1]["kind"] == "ReturnStmt"
    size = ast_path.stat().st_size
    assert 40 * 2**20 <= size <= 64 * 2**20, size
    print(f"512 C groups, {size:,} bytes of native Clang AST JSON; stable copies match")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="also generate and compare two large ASTs")
    args = parser.parse_args()
    schema = read_json(HERE / "schema-v1.json")
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)

    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        generated = tmp / "fixtures"
        generate("fixtures", generated)
        expected, _, _, _ = validate_fixtures(FIXTURES, validator)
        actual, ast, raw, provenance = validate_fixtures(generated, validator)
        for manifest in (expected, actual):
            del manifest["artifacts"][0]["file"]["sha256"]  # Native pointer IDs vary.
        assert actual == expected
        for name in ("clang-layout.txt", "clang-layout.json", "lean.ndjson"):
            assert (generated / name).read_bytes() == (FIXTURES / name).read_bytes(), name
        for source, stable in [(FIXTURES, tmp / "a.json"), (generated, tmp / "b.json")]:
            stable_ast(source / "clang-ast.json", stable)
        assert (tmp / "a.json").read_bytes() == (tmp / "b.json").read_bytes()
        check_conversion_rejections(ast, raw, provenance)
        print("small fixtures, schema, provenance and conversion checks passed")
        if args.large:
            check_large(tmp)


if __name__ == "__main__":
    main()
