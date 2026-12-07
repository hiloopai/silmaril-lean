#!/usr/bin/env python3
"""Turn the JSON-Schema-Test-Suite 2020-12 validation tests into kernel-checked Lean examples
over real bytes: each schema and instance is emitted as its JSON text, and the example states
what `Load.validateJsonText` reports for it.

Usage: suite.py SUITE_DIR [--check]

SUITE_DIR is a checkout of https://github.com/json-schema-org/JSON-Schema-Test-Suite at the
commit pinned below. Output: `Silmaril/Formats/JsonSchema/Suite.lean`; `--check` fails if it
differs from a fresh translation. For every test case compatible with 2020-12 the script
predicts one of:

* the suite's verdict (`.outcome .valid` / `.outcome .invalid`);
* `.outcome .undecided`, for the tests listed in `undecided.json` (a pattern outside
  `prefixRegex` is needed for the verdict);
* `.instanceMalformed`, for instances with an unpaired surrogate (outside the data model);
* a schema error of class `unsupported`, when the schema uses a standard keyword or reference
  form outside the slice (checked once per test case);
* for `optional/dependencies-compatibility.json`, which asks for draft-07 `dependencies`, the
  error class `unsupported` under `UnknownPolicy.reject`.

Every prediction is checked by the Lean kernel, so a wrong prediction fails the build. Only test
cases tagged `format-assertion` are not emitted (the suite's tag rule: this implementation does
not provide format assertion).
"""

import decimal
import json
import pathlib
import subprocess
import sys

COMMIT = "e2a68a15cd490750fd6b95e604e4054d7d978d1f"
OUT = pathlib.Path("Silmaril/Formats/JsonSchema/Suite.lean")
FUEL = 64
META = "https://json-schema.org/draft/2020-12/schema"

UNSUPPORTED = {"$anchor", "$dynamicRef", "$dynamicAnchor", "$vocabulary", "unevaluatedItems",
               "unevaluatedProperties"}
SCHEMA_ONE = {"not", "if", "then", "else", "items", "contains", "additionalProperties",
              "propertyNames", "contentSchema"}
SCHEMA_MANY = {"allOf", "anyOf", "oneOf", "prefixItems"}
SCHEMA_NAMED = {"properties", "patternProperties", "dependentSchemas", "$defs"}

# ("file: case description", test description) of the tests whose verdict needs a pattern
# outside prefixRegex. Each is checked to be `.outcome .undecided`.
UNDECIDED = {tuple(k) for k in json.loads(
    (pathlib.Path(__file__).parent / "undecided.json").read_text(encoding="utf-8"))}


def unsupported(s, root=True):
    """The first reason the loader rejects `s` as unsupported, or None."""
    if not isinstance(s, dict):
        return None
    for k, v in s.items():
        if k in UNSUPPORTED:
            return k
        if k == "$id" and not root:
            return "$id below the root"
        if k == "$schema" and root and v != META:
            return "$schema of another dialect"
        if k == "$ref" and isinstance(v, str) and not (v == "" or v == "#" or v.startswith("#/")):
            return "$ref to another resource or an anchor"
        if k in SCHEMA_ONE:
            r = unsupported(v, False)
        elif k in SCHEMA_MANY and isinstance(v, list):
            r = next((x for x in (unsupported(i, False) for i in v) if x), None)
        elif k in SCHEMA_NAMED and isinstance(v, dict):
            r = next((x for x in (unsupported(i, False) for i in v.values()) if x), None)
        else:
            r = None
        if r:
            return r
    return None


def dump(v):
    """JSON text with ASCII escapes; numbers keep their decimal spelling."""
    if v is None:
        return "null"
    if v is True or v is False:
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, decimal.Decimal):
        return str(v)
    if isinstance(v, str):
        return json.dumps(v)
    if isinstance(v, list):
        return "[" + ",".join(dump(x) for x in v) + "]"
    if isinstance(v, dict):
        return "{" + ",".join(json.dumps(k) + ":" + dump(x) for k, x in v.items()) + "}"
    raise TypeError(v)


def lean_bytes(v):
    text = dump(v)
    assert text.isascii()
    return '(u "%s")' % text.replace("\\", "\\\\").replace('"', '\\"')


def has_lone_surrogate(v):
    if isinstance(v, str):
        return any(0xD800 <= ord(c) <= 0xDFFF for c in v)
    if isinstance(v, list):
        return any(has_lone_surrogate(x) for x in v)
    if isinstance(v, dict):
        return any(has_lone_surrogate(k) or has_lone_surrogate(x) for k, x in v.items())
    return False


def compatible(spec, version=2020):
    if spec is None:
        return True
    ok = True
    for c in str(spec).split(","):
        op = "<=" if c.startswith("<=") else "=" if c.startswith("=") else ""
        v = int(c[len(op):])
        ok = version >= v if op == "" else version <= v if op == "<=" else version == v
        if version <= v:
            break
    return ok


def one_line(text):
    return " ".join(text.split())


def translate(root):
    tests = root / "validation" / "tests"
    files = sorted(tests.glob("*.json")) + sorted((tests / "optional").glob("*.json"))
    body, summary = [], []
    totals = {"verdict": 0, "undecided": 0, "malformed": 0, "unsupported": 0, "rejected": 0,
              "skipped": 0}
    for path in files:
        rel = path.relative_to(tests).as_posix()
        data = json.loads(path.read_text(encoding="utf-8"), parse_float=decimal.Decimal)
        cases = [c for c in data["tests"] if compatible(c.get("compatibility"))]
        if not cases:
            continue
        counts = dict.fromkeys(totals, 0)
        for c in cases:
            n = len(c["tests"])
            if "format-assertion" in c.get("tags", []):
                counts["skipped"] += n
                continue
            name = "s%d" % len(body)
            body.append("")
            body.append("-- %s: %s" % (rel, one_line(c["description"])))
            body.append("private def %s : Bytes := %s" % (name, lean_bytes(c["schema"])))
            if rel == "optional/dependencies-compatibility.json":
                body.append("example : rejectKind %s = some .unsupported := by decide +kernel" % name)
                counts["rejected"] += n
                continue
            why = unsupported(c["schema"])
            if why:
                body.append("example : schemaKind %s = some .unsupported := by decide +kernel -- %s"
                            % (name, why))
                counts["unsupported"] += n
                continue
            for t in c["tests"]:
                key = ("%s: %s" % (rel, one_line(c["description"])), one_line(t["description"]))
                if has_lone_surrogate(t["data"]):
                    expected, kind = '.instanceMalformed "a string with an unpaired surrogate"', "malformed"
                elif key in UNDECIDED:
                    expected, kind = ".outcome .undecided", "undecided"
                else:
                    expected = ".outcome .%s" % ("valid" if t["valid"] else "invalid")
                    kind = "verdict"
                body.append("example : run %s %s = %s := by decide +kernel -- %s" % (
                    name, lean_bytes(t["data"]), expected, one_line(t["description"])))
                counts[kind] += 1
        for k in totals:
            totals[k] += counts[k]
        parts = ["%d %s" % (counts[k], k) for k in totals if counts[k]]
        summary.append("* `%s`: %s" % (rel, ", ".join(parts)))
    head = [
        "module",
        "",
        "import Silmaril.Formats.JsonSchema.Load.Defs",
        "",
        "/-!",
        "# JSON-Schema-Test-Suite 2020-12 validation tests, from bytes",
        "",
        "Generated by `scripts/json-schema/suite.py` from",
        "https://github.com/json-schema-org/JSON-Schema-Test-Suite at",
        "`%s` (`validation/tests` and `validation/tests/optional`, test cases" % COMMIT,
        "compatible with 2020-12). Schemas and instances are their JSON texts; every example is",
        "what `Load.validateJsonText` reports, checked by the kernel, with fuel %d." % FUEL,
        "",
        "Tests by expected report:",
        "* %d with the suite's verdict (`valid`/`invalid`);" % totals["verdict"],
        "* %d `undecided` (a pattern outside `prefixRegex` decides them);" % totals["undecided"],
        "* %d `instanceMalformed` (an unpaired surrogate is outside the data model);"
        % totals["malformed"],
        "* %d in test cases whose schema is rejected as `unsupported` (checked once per case);"
        % totals["unsupported"],
        "* %d in `optional/dependencies-compatibility.json`, which asks for draft-07 `dependencies`:"
        % totals["rejected"],
        "  rejected under `UnknownPolicy.reject` (checked once per case);",
        "* %d not emitted: test cases tagged `format-assertion`." % totals["skipped"],
        "",
        "Per file:",
        "",
    ] + summary + [
        "-/",
        "",
        "namespace Silmaril.Formats.JsonSchema.Suite",
        "",
        "open Silmaril.Formats Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Load",
        "",
        "private def u (text : String) : Bytes := ⟨text.toUTF8⟩",
        "",
        "private def run (schema inst : Bytes) : Report :=",
        "  validateJsonText {} prefixRegex %d schema inst" % FUEL,
        "",
        "private def schemaKind (schema : Bytes) : Option ErrorKind :=",
        "  match loadBytes {} schema with | .error e => some e.kind | .ok _ => none",
        "",
        "private def rejectKind (schema : Bytes) : Option ErrorKind :=",
        "  match loadBytes { unknown := .reject } schema with | .error e => some e.kind | .ok _ => none",
    ]
    return "\n".join(head + body + ["", "end Silmaril.Formats.JsonSchema.Suite", ""])


def main():
    root = pathlib.Path(sys.argv[1])
    head = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True,
                          text=True, check=True).stdout.strip()
    if head != COMMIT:
        sys.exit("suite checkout is at %s, expected %s" % (head, COMMIT))
    text = translate(root)
    if "--check" in sys.argv[2:]:
        if OUT.read_text(encoding="utf-8") != text:
            sys.exit("%s is out of date" % OUT)
        return
    OUT.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
