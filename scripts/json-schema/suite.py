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
import urllib.parse
import pathlib
import subprocess
import sys

COMMIT = "e2a68a15cd490750fd6b95e604e4054d7d978d1f"
OUT = pathlib.Path("Silmaril/Formats/JsonSchema/Suite.lean")
FUEL = 64
META = "https://json-schema.org/draft/2020-12/schema"

UNSUPPORTED = {"$vocabulary"}
SCHEMA_ONE = {"not", "if", "then", "else", "items", "contains", "additionalProperties",
              "propertyNames", "contentSchema", "unevaluatedItems", "unevaluatedProperties"}
SCHEMA_MANY = {"allOf", "anyOf", "oneOf", "prefixItems"}
SCHEMA_NAMED = {"properties", "patternProperties", "dependentSchemas", "$defs"}

# ("file: case description", test description) of the tests whose verdict needs a pattern
# outside prefixRegex. Each is checked to be `.outcome .undecided`.
UNDECIDED = {tuple(k) for k in json.loads(
    (pathlib.Path(__file__).parent / "undecided.json").read_text(encoding="utf-8"))}


DEFAULT_BASE = "https://silmaril.invalid/root.json"
SCHEMA_KEYWORDS = SCHEMA_ONE
ARRAY_KEYWORDS = SCHEMA_MANY
MAP_KEYWORDS = SCHEMA_NAMED


# A port of `Silmaril.Formats.JsonSchema.Uri` (RFC 3986 Appendix B parsing, §5.2 resolution) and
# of the identifier walk of `Load`, used only to predict which test cases the loader rejects as
# unsupported. The kernel checks every prediction.
def uri_parse(s):
    frag = query = scheme = auth = None
    if "#" in s:
        s, frag = s.split("#", 1)
    if "?" in s:
        s, query = s.split("?", 1)
    for i, c in enumerate(s):
        if c in "/?#":
            break
        if c == ":":
            if i > 0:
                scheme, s = s[:i], s[i + 1:]
            break
    if s.startswith("//"):
        rest = s[2:]
        j = rest.find("/")
        auth, s = (rest, "") if j < 0 else (rest[:j], rest[j:])
    return [scheme, auth, s, query, frag]


def remove_dots(path):
    absolute = path.startswith("/")
    segs = (path[1:] if absolute else path).split("/")
    out = []
    for i, seg in enumerate(segs):
        last = i == len(segs) - 1
        if seg == ".":
            if last:
                out.append("")
        elif seg == "..":
            if out:
                out.pop()
            if last:
                out.append("")
        else:
            out.append(seg)
    return ("/" if absolute else "") + "/".join(out)


def uri_resolve(base, ref):
    b, r = uri_parse(base), uri_parse(ref)
    if r[0] is not None:
        return [r[0], r[1], remove_dots(r[2]), r[3], r[4]]
    if r[1] is not None:
        return [b[0], r[1], remove_dots(r[2]), r[3], r[4]]
    if r[2] == "":
        return [b[0], b[1], b[2], r[3] if r[3] is not None else b[3], r[4]]
    if r[2].startswith("/"):
        return [b[0], b[1], remove_dots(r[2]), r[3], r[4]]
    if b[1] is not None and b[2] == "":
        merged = "/" + r[2]
    else:
        merged = b[2][: b[2].rfind("/") + 1] + r[2]
    return [b[0], b[1], remove_dots(merged), r[3], r[4]]


def uri_render(u, fragment=True):
    out = (u[0] + ":" if u[0] is not None else "") + ("//" + u[1] if u[1] is not None else "") + u[2]
    out += "?" + u[3] if u[3] is not None else ""
    if fragment and u[4] is not None:
        out += "#" + u[4]
    return out


def base_of(base, obj):
    if isinstance(obj.get("$id"), str):
        return uri_render(uri_resolve(base, obj["$id"]), fragment=False)
    return base


def ref_key(base, ref):
    u = uri_resolve(base, ref)
    res = uri_render(u, fragment=False)
    f = u[4] or ""
    if f.startswith("/"):
        f = urllib.parse.unquote(f)
    return res + "#" + f


def esc(k):
    return k.replace("~", "~0").replace("/", "~1")


def children(path, obj):
    for k, v in obj.items():
        if k in SCHEMA_KEYWORDS:
            yield path + "/" + esc(k), v
        elif k in ARRAY_KEYWORDS and isinstance(v, list):
            for i, x in enumerate(v):
                yield path + "/" + esc(k) + "/" + str(i), x
        elif k in MAP_KEYWORDS and isinstance(v, dict):
            for n, x in v.items():
                yield path + "/" + esc(k) + "/" + esc(n), x


def collect(doc, base, path, j, reg):
    if isinstance(j, dict):
        b = base_of(base, j)
        if isinstance(j.get("$id"), str):
            reg["resources"].setdefault(b, (doc, path))
        for k in ("$anchor", "$dynamicAnchor"):
            if isinstance(j.get(k), str):
                reg["anchors"].setdefault(b + "#" + j[k], (doc, path))
        reg["bases"][(doc, path)] = b
        for p, x in children(path, j):
            collect(doc, b, p, x, reg)
    else:
        reg["bases"][(doc, path)] = base


def navigate(j, pointer):
    if pointer == "":
        return True, j
    for t in pointer[1:].split("/"):
        t = t.replace("~1", "/").replace("~0", "~")
        if isinstance(j, dict) and t in j:
            j = j[t]
        elif isinstance(j, list) and t.isdigit() and int(t) < len(j):
            j = j[int(t)]
        else:
            return False, None
    return True, j


def base_at(reg, loc):
    if loc in reg["bases"]:
        return reg["bases"][loc]
    best = None
    for (d, p), b in reg["bases"].items():
        if d == loc[0] and (loc[1] == p or loc[1].startswith(p + "/")):
            if best is None or len(p) > len(best[0]):
                best = (p, b)
    return best[1] if best else None


def unsupported(schema, externals):
    """The first reason `Load.loadWith` rejects the case as unsupported, or None."""
    docs = [(DEFAULT_BASE, schema)] + [(uri_render(uri_parse(u), False), j) for u, j in externals]
    reg = {"resources": {}, "anchors": {}, "bases": {}}
    for i, (u, j) in enumerate(docs):
        reg["resources"].setdefault(u, (i, ""))
        collect(i, u, "", j, reg)
    pending, done = [(DEFAULT_BASE, (0, ""), schema, True)], set()
    while pending:
        base, loc, j, root = pending.pop()
        stack = [(base, loc[1], j, root)]
        while stack:
            b, path, x, rt = stack.pop()
            if not isinstance(x, dict):
                continue
            b = base_of(b, x)
            rt = rt or isinstance(x.get("$id"), str)
            for k, v in x.items():
                if k in UNSUPPORTED:
                    return k
                if k == "$schema" and rt and v != META:
                    return "$schema of another dialect"
                if k in ("$ref", "$dynamicRef") and isinstance(v, str):
                    key = ref_key(b, v)
                    if key in done:
                        continue
                    done.add(key)
                    res, frag = key.split("#", 1)
                    if res not in reg["resources"]:
                        return "$ref to a resource that is not given"
                    d, rp = reg["resources"][res]
                    tloc = (d, rp + frag) if frag == "" or frag.startswith("/") else reg["anchors"].get(key)
                    if tloc is None:
                        continue
                    ok, tj = navigate(docs[tloc[0]][1], tloc[1])
                    if ok:
                        pending.append((base_at(reg, tloc) or res, tloc, tj, tloc[1] == ""))
            for p, c in children(path, x):
                stack.append((b, p, c, False))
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
            externals = list(c.get("externalSchemas", {}).items())
            ext = "e" + name[1:]
            body.append("private def %s : List (String × Bytes) := [%s]" % (ext, ", ".join(
                '(%s, %s)' % (json.dumps(u), lean_bytes(j)) for u, j in externals)))
            if rel == "optional/dependencies-compatibility.json":
                body.append("example : rejectKind %s = some .unsupported := by decide +kernel" % name)
                counts["rejected"] += n
                continue
            why = unsupported(c["schema"], externals)
            if why:
                body.append("example : schemaKind %s %s = some .unsupported := by decide +kernel -- %s"
                            % (ext, name, why))
                counts["unsupported"] += n
                continue
            fixtures = []
            for t in c["tests"]:
                key = ("%s: %s" % (rel, one_line(c["description"])), one_line(t["description"]))
                if has_lone_surrogate(t["data"]):
                    expected, kind = '.instanceMalformed "a string with an unpaired surrogate"', "malformed"
                elif key in UNDECIDED:
                    expected, kind = ".outcome .undecided", "undecided"
                else:
                    expected = ".outcome .%s" % ("valid" if t["valid"] else "invalid")
                    kind = "verdict"
                fixtures.append((lean_bytes(t["data"]), expected, one_line(t["description"])))
                counts[kind] += 1
            if len(fixtures) == 1:
                instance, expected, description = fixtures[0]
                body.append("example : run %s %s %s = %s := by decide +kernel -- %s" % (
                    ext, name, instance, expected, description))
            elif fixtures:
                body.append("example : reportsAgree %s %s [" % (ext, name))
                for index, (instance, expected, description) in enumerate(fixtures):
                    comma = "," if index + 1 < len(fixtures) else ""
                    body.append("    (%s, %s)%s -- %s" % (instance, expected, comma, description))
                body.append("  ] := by")
                body.append("  apply reportsAgree_of_runAll")
                body.append("  decide +kernel")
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
        "compatible with 2020-12). Schemas and instances are their JSON texts. The kernel checks",
        "each `Load.validateJsonTextWith` report at fuel %d. Instances from the same upstream case" % FUEL,
        "share a schema load. The main schema has retrieval URI `Load.defaultBase`. A case's",
        "`externalSchemas` supply the external documents under their retrieval URIs. Nothing is retrieved.",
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
        "private def run (ext : List (String × Bytes)) (schema inst : Bytes) : Report :=",
        "  validateJsonTextWith {} prefixRegex %d defaultBase ext schema inst" % FUEL,
        "",
        "private def runAll (ext : List (String × Bytes)) (schema : Bytes) (instances : List Bytes) :",
        "    List Report :=",
        "  match loadBytesWith {} defaultBase ext schema with",
        "  | .error e => instances.map fun _ => .schemaError e",
        "  | .ok doc => instances.map fun inst =>",
        "    match readJson inst with",
        "    | .error reason => .instanceMalformed reason",
        "    | .ok value => checkJson (Dialect.json prefixRegex) doc %d value" % FUEL,
        "",
        "private theorem runAll_eq (ext : List (String × Bytes)) (schema : Bytes) (instances : List Bytes) :",
        "    runAll ext schema instances = instances.map (run ext schema) := by",
        "  cases loaded : loadBytesWith {} defaultBase ext schema <;>",
        "    simp only [runAll, loaded] <;> apply List.map_congr_left <;>",
        "    intro inst _ <;> simp only [run, validateJsonTextWith, loaded]",
        "  cases readJson inst <;> rfl",
        "",
        "private def reportsAgree (ext : List (String × Bytes)) (schema : Bytes)",
        "    (fixtures : List (Bytes × Report)) : Prop :=",
        "  fixtures.map (run ext schema ∘ Prod.fst) = fixtures.map Prod.snd",
        "",
        "-- Share the kernel's schema load across the instances in one upstream test case.",
        "private theorem reportsAgree_of_runAll (ext : List (String × Bytes)) (schema : Bytes)",
        "    (fixtures : List (Bytes × Report))",
        "    (h : runAll ext schema (fixtures.map Prod.fst) = fixtures.map Prod.snd) :",
        "    reportsAgree ext schema fixtures := by",
        "  simpa only [reportsAgree, runAll_eq, List.map_map] using h",
        "",
        "private def schemaKind (ext : List (String × Bytes)) (schema : Bytes) : Option ErrorKind :=",
        "  match loadBytesWith {} defaultBase ext schema with",
        "  | .error e => some e.kind",
        "  | .ok _ => none",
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
