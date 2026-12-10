"""Check target-specific availability on the pinned file and a line-preserving slice."""

import json
import os
import re

from check import HERE, run
from link import assertions

DEFAULTS = ("defaultCompare", "defaultLess", "defaultLessEq", "defaultGreater", "defaultGreaterEq")
PAIR = "pairEqualBy"
ALIAS = "viaPair"
ORIGINAL = "library/basic_classes.lem"
SLICE = "basic_slice/basic_classes.lem"
RANGES = ((5, 5), (86, 91), (166, 204), (263, 269), (316, 318))

FACADE = """include import Basic_classes
declare ascii_rep function pairEqualBy = `viaPair`
let cmp (l : bool) (e : bool) = genericCompare (fun x y -> l) (fun x y -> e) true false
assert first : (match cmp true true with LT -> true | _ -> false end)
assert second : (match cmp false true with EQ -> true | _ -> false end)
assert last : (match cmp false false with GT -> true | _ -> false end)
"""


def write_slice(src, original, name, ranges):
    """Retain original bytes at selected lines, so diagnostics use upstream line numbers."""
    lines = (src / original).read_bytes().splitlines(keepends=True)
    selected = {i for lo, hi in ranges for i in range(lo, hi + 1)}
    (src / name).write_bytes(b"".join(lines[i - 1] if i in selected else b"\n"
                                      for i in range(1, max(selected) + 1)))


def clients(src):
    """Only the sliced clients have a sibling Basic_classes shadowing the original."""
    roots = {}
    for group in ("availability", "basic_slice"):
        (src / group).mkdir()
        calls = {x: x + " true false" for x in DEFAULTS}
        if group == "availability":
            module = "Basic_classes"
            calls[PAIR] = "pairEqualBy unsafe_structural_equality unsafe_structural_equality (true, true) (true, false)"
        else:
            module = "Facade"
            for x in (PAIR, ALIAS):
                calls[x] = x + " (fun x y -> x) (fun x y -> x) (true, true) (true, false)"
            write_slice(src, ORIGINAL, SLICE, RANGES)
            roots[SLICE] = dict(group=group, case="slice", original=ORIGINAL, ranges=RANGES)
        bodies = {x: "let used = " + call for x, call in calls.items()}
        bodies["inactive"] = "\n".join(f"let {{ocaml}} off{i} = {call}" for i, call in enumerate(calls.values()))
        if group == "availability":
            bodies["functions"] = "let same (f : bool -> bool) (g : bool -> bool) = unsafe_structural_equality f g"
        texts = {x: f"open import {module}\n{body}\n" for x, body in bodies.items()}
        if group == "basic_slice":
            texts["facade"] = FACADE
        for case, text in texts.items():
            name = f"{group}/{case.lower()}.lem"
            (src / name).write_text(text, encoding="utf-8")
            roots[name] = dict(group=group, case=case, source=text)
    return roots


def signatures(printed):
    """The reference printer wraps long types over several indented lines."""
    result = {}
    for name in (*DEFAULTS, PAIR):
        matches = re.findall(rf"^  val {name} : (.*(?:\n   .*)*)", printed, re.M)
        if len(matches) != 1:
            raise SystemExit(f"expected one printed type for {name}")
        result[name] = " ".join(matches[0].split())
    return result


def check_sites(result, target, path, printed):
    if result["phase"] != "ok":
        raise SystemExit(f"failed {target} link for {path}: {result}")
    sites = [s for s in result["installations"] if s["file"] == path]
    recorded = []
    confirmed = []
    for site in sites:
        sig = site["unavailable"]
        if sig:
            name = sig["name"]
            scheme = "forall " + " ".join("'" + x for x in sig["params"]) + ". " + sig["type"]
            if sig["ascii"] or site["values"] or site["foreign"] or scheme != printed[name]:
                raise SystemExit(f"unexpected {target} type-only publication of {name}")
            recorded.append((name, site["line"], site["awaitUndefined"]))
        if site["confirmsUndefined"]:
            confirmed.append((site["confirmsUndefined"], site["line"]))
    first = 173 if target == "hol" else 174
    expected = [(name, 166 + i, True) for i, name in enumerate(DEFAULTS)] + [(PAIR, 316, False)]
    directives = [(name, first + 5 * i) for i, name in enumerate(DEFAULTS)]
    if (recorded != expected or confirmed != directives or not result["separated"]
            or not {263, 267}.issubset(s["line"] for s in sites)
            or ["Basic_classes", "genericCompare"] not in result["definitions"]):
        raise SystemExit(f"incomplete Basic_classes sites at {path} on {target}")


def verify(row, target):
    case = row["case"]
    data = row[target]
    ref = data["upstream"]
    active = case in (*DEFAULTS, PAIR, ALIAS)
    if case in DEFAULTS:
        # Lem prints the environment before checking undefined symbols during emission.
        expected = f"constant 'Basic_classes.{case}' is explicitly declared undefined for target {target}"
        agreed = ref["phase"] == "checked" and not ref["emitted"] and expected in ref["message"]
    elif case in (PAIR, ALIAS):
        expected = f"unbound variable for targets {{{target}}}: {case}"
        agreed = ref["phase"] == "type" and expected in ref["message"]
    else:
        agreed = ref["phase"] == "checked" and ref["emitted"]
    if not agreed:
        raise SystemExit(f"unexpected reference availability of {row['path']} on {target}")
    if active and data["standard"]["phase"] == "ok":
        raise SystemExit(f"standard linker exported unavailable {case} on {target}")
    # On the original library only the logical policy reaches the call.
    # Test both policies on the slice, where no full quantifier is necessary.
    for mode in (("logical", "standard") if row["group"] == "basic_slice" else ("logical",)):
        verify_use(row, target, data[mode], active)


def verify_use(row, target, result, active):
    case = row["case"]
    if active:
        name = PAIR if case == ALIAS else case
        if (result.get("file") != row["path"] or result.get("line") != 2
                or "unavailable" not in result["message"] or name not in result["message"]):
            raise SystemExit(f"expected {target} rejection at the call of {case}: {result}")
    elif result["phase"] != "ok":
        raise SystemExit(f"failed {target} link for {case}: {result}")
    elif case == "slice":
        check_sites(result, target, SLICE, row[target]["upstream"]["signatures"])
    elif case == "facade":
        aliases = [alias for s in result["installations"] for alias in s["unavailableAliases"]]
        if aliases != [[ALIAS, ["Basic_classes", PAIR]]] or not result["separated"]:
            raise SystemExit(f"missing canonical re-export on {target}")
    elif case == "functions" and ["Functions", "same"] not in result["definitions"]:
        raise SystemExit(f"missing equality on functions in {target} client")
    elif case == "inactive" and result["rootJobs"] != 0:
        raise SystemExit(f"unexpected live binding in excluded {target} client")


def replay_facade(src, work, row, targets):
    """Compare all three outcomes of the original genericCompare with emitted OCaml."""
    d = work / "basic-ocaml"
    d.mkdir()
    run(src / "bin/lem", "-ocaml", "-wl", "ign", "-auxiliary_level", "all", "-outdir", d,
        "library/bool.lem", SLICE, row["path"], cwd=src, env=dict(os.environ, LEMLIB="library"))
    # Bool's auxiliary file is exercised by replay_bool.
    (d / "lem_boolAuxiliary.ml").rename(work / "basic_boolAuxiliary.ml")
    expected = [[["Facade", label], True] for label in ("first", "second", "last")]
    assertions(d, expected)
    for t in targets:
        claims = [c for c in row[t]["standard"]["claims"] if c[0][0] == "Facade"]
        if claims != expected:
            raise SystemExit(f"genericCompare outcomes differ on {t}")
    row["ocaml"] = expected


def logical_prefix(src, work, row, targets):
    """Certify the exact text, both logical links and the shallow equality laws in Lean."""
    proof = (HERE / "library/BasicPrefix.lean").read_text(encoding="utf-8")
    files = [f'{json.dumps(name)} => {json.dumps((src / name).read_bytes().decode(), ensure_ascii=False)}'
             for name in row["closure"]]
    proof += "\nprivate def files := lem_files% [" + ",\n".join(files) + "]\n"
    for t in targets:
        proof += f"example : ImportsEquality .{t} (textsOf files) := imported files (by intro q; lem_rfl)\n"
    replay = work / "LinkedPrefix.lean"
    replay.write_text(proof, encoding="utf-8")
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", replay)
    for t in targets:
        row[t]["logicalImport"] = ["Basic_classes", "unsafe_structural_equality"]
