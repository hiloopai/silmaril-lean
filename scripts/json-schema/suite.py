#!/usr/bin/env python3
"""Translate the JSON-Schema-Test-Suite 2020-12 validation tests that lie in the slice of
`Silmaril.Formats.JsonSchema` into kernel-checked Lean examples.

Usage: suite.py SUITE_DIR [--check]

SUITE_DIR is a checkout of https://github.com/json-schema-org/JSON-Schema-Test-Suite at
the commit pinned below. The output is `Silmaril/Formats/JsonSchema/Suite.lean`; `--check`
fails if that file differs from a fresh translation. A test case is translated when its
schema uses only implemented keywords, `$ref` only in the form `#/$defs/<name>` (with `$defs`
at the root), patterns only in the `prefixRegex` fragment, and instances with no lone
surrogates. Cases tagged `format-assertion` need a behaviour this slice does not provide (the
suite's tag rule). Every other compatible test is counted with the reason it was left out.
"""

import decimal
import json
import pathlib
import subprocess
import sys
from fractions import Fraction

COMMIT = "e2a68a15cd490750fd6b95e604e4054d7d978d1f"
OUT = pathlib.Path("Silmaril/Formats/JsonSchema/Suite.lean")
FUEL = 64
META = "https://json-schema.org/draft/2020-12/schema"

NUM = {"multipleOf", "maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum"}
NAT = {"maxLength", "minLength", "maxItems", "minItems", "maxContains", "minContains",
       "maxProperties", "minProperties"}
ONE = {"not": "not", "if": "ifSchema", "then": "thenSchema", "else": "elseSchema",
       "items": "items", "contains": "contains", "additionalProperties": "additionalProperties",
       "propertyNames": "propertyNames"}
MANY = {"allOf", "anyOf", "oneOf", "prefixItems"}
NAMED = {"properties", "patternProperties", "dependentSchemas"}
UNSUPPORTED = {"$id", "$anchor", "$dynamicRef", "$dynamicAnchor", "$recursiveRef",
               "$recursiveAnchor", "$vocabulary", "unevaluatedItems", "unevaluatedProperties"}
META_CHARS = set("\\^$.|?*+()[]{}")


class Skip(Exception):
    pass


def lean_string(s):
    out = []
    for ch in s:
        c = ord(ch)
        if 0xD800 <= c <= 0xDFFF:
            raise Skip("lone surrogate")
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif c < 0x20 or c == 0x7F:
            out.append("\\u%04X" % c)
        elif c >= 0x80:
            out.append("\\u%04X" % c if c < 0x10000 else ch)
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_rat(x):
    q = Fraction(x)
    if q.denominator == 1:
        return "(%d : Rat)" % q.numerator if q.numerator >= 0 else "(-%d : Rat)" % -q.numerator
    return "((%d : Rat) / %d)" % (q.numerator, q.denominator)


def lean_json(v):
    if v is None:
        return ".null"
    if v is True or v is False:
        return ".bool %s" % ("true" if v else "false")
    if isinstance(v, (int, decimal.Decimal)):
        return ".number %s" % lean_rat(v)
    if isinstance(v, str):
        return ".string %s" % lean_string(v)
    if isinstance(v, list):
        return ".array [%s]" % ", ".join(lean_json(x) for x in v)
    if isinstance(v, dict):
        return ".object [%s]" % ", ".join("(%s, %s)" % (lean_string(k), lean_json(x))
                                         for k, x in v.items())
    raise Skip("value")


def nat(v):
    q = Fraction(v)
    if q.denominator != 1 or q < 0:
        raise Skip("non-integral count")
    return str(q.numerator)


def pattern(p):
    if not (p.startswith("^") and not any(c in META_CHARS for c in p[1:])):
        raise Skip("pattern outside prefixRegex")
    return lean_string(p)


def schema(s, root=False):
    if s is True or s is False:
        return ".bool %s" % ("true" if s else "false")
    if not isinstance(s, dict):
        raise Skip("non-schema")
    kws = []
    for k, v in s.items():
        if k == "$defs" and root:
            continue
        if k == "$schema":
            if v != META:
                raise Skip("$schema other than 2020-12")
            continue
        if k in UNSUPPORTED or k == "$defs":
            raise Skip(k)
        if k == "dependencies":
            # 2020-12 makes this an unknown keyword; the optional suite asks for draft-07 behaviour.
            raise Skip("dependencies (draft-07 keyword)")
        if k == "$ref":
            name = v[len("#/$defs/"):] if v.startswith("#/$defs/") else None
            if not name or any(c in name for c in "/~%"):
                raise Skip("$ref other than #/$defs/<name>")
            kws.append(".ref %s" % lean_string(name))
        elif k == "type":
            names = v if isinstance(v, list) else [v]
            kws.append(".type [%s]" % ", ".join(lean_string(t) for t in names))
        elif k == "enum":
            kws.append(".enum [%s]" % ", ".join(lean_json(x) for x in v))
        elif k == "const":
            kws.append(".const (%s)" % lean_json(v))
        elif k in NUM:
            if isinstance(v, bool) or not isinstance(v, (int, decimal.Decimal)):
                raise Skip("non-numeric bound")
            kws.append(".%s %s" % (k, lean_rat(v)))
        elif k in NAT:
            kws.append(".%s %s" % (k, nat(v)))
        elif k == "pattern":
            kws.append(".pattern %s" % pattern(v))
        elif k == "uniqueItems":
            kws.append(".uniqueItems %s" % ("true" if v else "false"))
        elif k == "required":
            kws.append(".required [%s]" % ", ".join(lean_string(n) for n in v))
        elif k == "dependentRequired":
            kws.append(".dependentRequired [%s]" % ", ".join(
                "(%s, [%s])" % (lean_string(n), ", ".join(lean_string(r) for r in rs))
                for n, rs in v.items()))
        elif k in ONE:
            kws.append(".%s (%s)" % (ONE[k], schema(v)))
        elif k in MANY:
            kws.append(".%s [%s]" % (k, ", ".join(schema(x) for x in v)))
        elif k in NAMED:
            if k == "patternProperties":
                for p in v:
                    pattern(p)
            kws.append(".%s [%s]" % (k, ", ".join(
                "(%s, %s)" % (lean_string(n), schema(x)) for n, x in v.items())))
        else:
            kws.append(".annotation %s (%s)" % (lean_string(k), lean_json(v)))
    return ".obj [%s]" % ", ".join(kws)


def document(s):
    defs = []
    if isinstance(s, dict) and "$defs" in s:
        defs = ["(%s, %s)" % (lean_string(n), schema(x)) for n, x in s["$defs"].items()]
    return "⟨[%s], %s⟩" % (", ".join(defs), schema(s, root=True))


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


def translate(root):
    tests = root / "validation" / "tests"
    files = sorted(tests.glob("*.json")) + sorted((tests / "optional").glob("*.json"))
    lines, summary = [], []
    total = included = 0
    for path in files:
        rel = path.relative_to(tests).as_posix()
        data = json.loads(path.read_text(encoding="utf-8"), parse_float=decimal.Decimal)
        cases = [c for c in data["tests"] if compatible(c.get("compatibility"))]
        n_all = sum(len(c["tests"]) for c in cases)
        if n_all == 0:
            continue
        n_in, reasons = 0, {}
        for c in cases:
            try:
                if "format-assertion" in c.get("tags", []):
                    raise Skip("format-assertion tag")
                if "externalSchemas" in c:
                    raise Skip("externalSchemas")
                doc = document(c["schema"])
                body = []
                for t in c["tests"]:
                    body.append((t, "%s" % lean_json(t["data"])))
            except Skip as e:
                reasons[str(e)] = reasons.get(str(e), 0) + len(c["tests"])
                continue
            lines.append("")
            lines.append("-- %s: %s" % (rel, c["description"].replace("\n", " ")))
            lines.append("private def d%d : Document := %s" % (len(lines), doc))
            name = "d%d" % (len(lines) - 1)
            for t, inst in body:
                lines.append("example : run %s (%s) = some %s := by decide +kernel -- %s" % (
                    name, inst, "true" if t["valid"] else "false",
                    t["description"].replace("\n", " ")))
                n_in += 1
        total += n_all
        included += n_in
        why = "; ".join("%d %s" % (n, r) for r, n in sorted(reasons.items()))
        left = " (left out: %s)" % why if why else ""
        summary.append("* `%s`: %d of %d%s" % (rel, n_in, n_all, left))
    head = [
        "module",
        "",
        "import Silmaril.Formats.JsonSchema.Defs",
        "",
        "/-!",
        "# JSON-Schema-Test-Suite, 2020-12 validation tests in the implemented slice",
        "",
        "Generated by `scripts/json-schema/suite.py` from",
        "https://github.com/json-schema-org/JSON-Schema-Test-Suite at `%s`" % COMMIT,
        "(`validation/tests`, top level and `optional`, cases compatible with 2020-12). Each",
        "`example` is the suite's expected verdict, checked by the kernel with fuel %d." % FUEL,
        "",
        "Translated tests: %d of %d compatible tests. Per file (translated of compatible):"
        % (included, total),
        "",
    ] + summary + [
        "-/",
        "",
        "namespace Silmaril.Formats.JsonSchema.Suite",
        "",
        "open Silmaril.Formats.JsonSchema",
        "",
        "private def run (doc : Document) (v : Json) : Option Bool :=",
        "  validate (Dialect.json prefixRegex) doc %d v" % FUEL,
    ]
    return "\n".join(head + lines + ["", "end Silmaril.Formats.JsonSchema.Suite", ""])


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
