#!/usr/bin/env python3
"""Bind the emitted-source control certificates to the pinned C and Lean inputs."""

import argparse
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
DEFS = Path("Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted")
PROOFS = Path("Silmaril/Proofs/Formats/Sqlite/Grammar/Lemon/Emitted")
NAMESPACE = "Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted"
CHUNK_SIZE = 12


def require(condition, message):
    if not condition:
        raise ValueError(message)


def one(pattern, text, name):
    matches = re.findall(pattern, text, re.MULTILINE)
    require(len(matches) == 1, f"expected one {name}, got {len(matches)}")
    return matches[0]


def read_emitted(path):
    # -l suppresses line directives. The first three lines give the input pathname.
    c_source = path.read_bytes().split(b"\n", 3)[3]
    text = re.sub(r"/\*.*?\*/", "", c_source.decode("utf-8"), flags=re.DOTALL)

    def macro(name):
        digits = one(rf"^#define[ \t]+{name}[ \t]+([0-9]+|\([0-9]+\))[ \t]*$", text, name)
        return int(digits.strip("()"))

    def initializer(name):
        return one(rf"^static const [^\n]+\b{name}\[\] = \{{([^}}]*)\}};", text, name)

    def numbers(name):
        entries = initializer(name).strip().removesuffix(",").split(",")
        require(all(re.fullmatch(r"\s*-?[0-9]+\s*", entry) for entry in entries),
                f"nondecimal initializer in {name}")
        return [int(entry) for entry in entries]

    bounds = [macro(name) for name in (
        "YY_MAX_SHIFT", "YY_MIN_SHIFTREDUCE", "YY_MAX_SHIFTREDUCE",
        "YY_ERROR_ACTION", "YY_ACCEPT_ACTION", "YY_NO_ACTION",
        "YY_MIN_REDUCE", "YY_MAX_REDUCE")]
    states, terminals, rules = map(macro, ("YYNSTATE", "YYNTOKEN", "YYNRULE"))
    require(macro("YYNOERRORRECOVERY") == 1 and not re.search(
        r"^#\s*define[ \t]+YYERRORSYMBOL\b", text, re.M), "unsupported recovery profile")
    require(macro("YYFALLBACK") == 1, "expected a fallback table")
    wildcard = macro("YYWILDCARD")
    shifts, gotos, defaults = map(numbers, ("yy_shift_ofst", "yy_reduce_ofst", "yy_default"))
    actions, tags = map(numbers, ("yy_action", "yy_lookahead"))
    lhs, arity, fallback = map(numbers, ("yyRuleInfoLhs", "yyRuleInfoNRhs", "yyFallback"))
    names = initializer("yyTokenName").strip().removesuffix(",").split(",")
    require(all(re.fullmatch(r'\s*"[A-Za-z0-9_$]+"\s*', name) for name in names),
            "unsupported symbol name")
    names = [json.loads(name) for name in names]
    require(names[0] == "$" and len(names) == macro("YYNOCODE") == len(set(names)),
            "bad symbol table or EOF")
    require(len(lhs) == len(arity) == rules and all(terminals <= n < len(names) for n in lhs)
            and all(-128 <= n <= 0 for n in arity), "bad rule metadata")
    require(len(shifts) == len(defaults) == states == macro("YY_SHIFT_COUNT") + 1
            and len(gotos) == macro("YY_REDUCE_COUNT") + 1 <= states, "bad row counts")
    require(bounds[0] == states - 1 < bounds[1] <= bounds[2]
            and bounds[2] - bounds[1] + 1 == bounds[7] - bounds[6] + 1 == rules
            and bounds[2] < bounds[3] < bounds[4] < bounds[5] < bounds[6],
            "bad action code ranges")
    require(len(actions) == macro("YY_ACTTAB_COUNT") and len(tags) >= len(actions)
            and all(tag in (terminals, len(names)) for tag in tags[len(actions):]),
            "bad action table length or lookahead padding")
    require(all(0 <= offset <= len(actions) and offset + terminals <= len(tags)
                for offset in shifts), "shift window outside the lookaheads")
    require(len(fallback) == terminals and fallback[0] == 0 and 0 < wildcard < terminals
            and all(0 <= target < terminals and fallback[target] == 0 for target in fallback),
            "bad wildcard or chained fallback")
    return {
        "sha256": hashlib.sha256(c_source).hexdigest(),
        "actions": actions, "lookaheads": tags, "bounds": bounds, "terminals": terminals,
        "symbols": [("T:" if i < terminals else "N:") + name for i, name in enumerate(names)],
        "shifts": shifts, "gotos": gotos, "defaults": defaults, "fallback": fallback,
        "wildcard": wildcard, "lhs": lhs, "arity": arity,
    }


def quoted(value):
    require(value.isascii(), "expected ASCII")
    return json.dumps(value)


def option(value, render):
    return "none" if value is None else f"(some {render(value)})"


def integer(value):
    return f"({value})" if value < 0 else str(value)


def record(*values):
    return "⟨" + ", ".join(values) + "⟩"


def rule_id(value):
    return record(str(value))


def symbol(value):
    kind, name = value.split(":", 1)
    if kind == "N":
        return f".nonterminal {quoted(name)}"
    require(kind == "T", f"unknown symbol kind {kind}")
    return ".terminal .eof" if name == "$" else f".terminal (.token {quoted(name)})"


def decision(value):
    action, target = value
    if action in ("accept", "error"):
        return f".{action}"
    if action == "shift":
        return f".shift {target}"
    require(action in ("shiftReduce", "reduce"), f"unknown decision {action}")
    return f".{action} {rule_id(target)}"


def sequence(values, *, array=False, width=100, indent="  "):
    result = "#[" if array else "["
    line = indent
    for item in values:
        if len(line) > len(indent) and len(line) + len(item) > width:
            result += "\n" + line.rstrip()
            line = indent
        line += item + ", "
    if result.endswith("[") and len(line) + len(result) <= width:
        return result + line.strip().removesuffix(",") + "]"
    return result + "\n" + line.rstrip().removesuffix(",") + "]"


def chunks(values):
    return [values[i:i + CHUNK_SIZE] for i in range(0, len(values), CHUNK_SIZE)]


def lean_source(profile, c_data, lean):
    require(c_data["symbols"] == lean["symbols"], "symbol identities differ")
    require(len(c_data["shifts"]) == len(lean["nativeStates"]) == len(lean["rows"])
            and len(c_data["lhs"]) == len(lean["nativeRules"]) == len(lean["rules"]),
            "identity map length differs")
    goto_offset = c_data["gotos"] + [None] * (len(c_data["shifts"]) - len(c_data["gotos"]))
    packed_rows = [record(str(state), integer(shift), option(goto, integer), str(default))
                   for state, shift, goto, default in
                   zip(lean["nativeStates"], c_data["shifts"], goto_offset, c_data["defaults"])]
    sparse_rows = [
        record(str(row["state"]), decision(row["default"]),
               sequence((f"({code}, {decision(action)})" for code, action in row["cells"]),
                        indent="    "))
        for row in lean["rows"]
    ]
    packed_chunks, sparse_chunks = chunks(packed_rows), chunks(sparse_rows)
    imports = "public import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Defs"
    lines = [
        "module", imports, "",
        "/- Generated by tools/sqlite-lemon/emit-control.py.",
        f"   SHA-256 of emitted parse.c after its three-line path header: {c_data['sha256']} -/",
        "@[expose] public section",
        f"namespace {NAMESPACE}.{profile}", "",
        "open Silmaril.Formats.Lemon.Table",
        "open Silmaril.Formats.Lemon.Table.Runtime.Emitted", "",
        "set_option maxRecDepth 8192", "",
    ]
    for index, (packed, sparse) in enumerate(zip(packed_chunks, sparse_chunks)):
        lines.extend([
            f"def packed{index} : List PackedRow := {sequence(packed)}", "",
            f"def normalized{index} : List SparseRow := {sequence(sparse)}", "",
        ])
    for field in ("actions", "lookaheads"):
        values = c_data[field]
        for index, start in enumerate(range(0, len(values), 256)):
            block = sequence(map(str, values[start:start + 256]))
            lines.extend([f"def {field}{index} : List Nat := {block}", ""])
    lines.append("def source : PackedSource where")
    for field in ("actions", "lookaheads"):
        blocks = [f"{field}{i}" for i, _ in enumerate(range(0, len(c_data[field]), 256))]
        lines.append(f"  {field} := " + sequence(blocks, indent="    ") + ".flatten")
    lines.extend([
        "  rows := " + sequence((f"packed{i}" for i in range(len(packed_chunks))), indent="    "),
        "  actionCodes := " + record(*map(str, c_data["bounds"])),
        "  terminals := " + str(c_data["terminals"]),
        "  symbols := " + sequence(map(symbol, c_data["symbols"]), array=True, indent="    "),
        "  states := " + sequence(map(str, lean["nativeStates"]), array=True, indent="    "),
        "  rules := " + sequence(map(rule_id, lean["nativeRules"]), array=True, indent="    "),
        "  fallback := " + sequence(map(str, c_data["fallback"]), indent="    "),
        "  wildcard := " + option(c_data["wildcard"], str),
        "  lhs := " + sequence(map(str, c_data["lhs"]), indent="    "),
        "  negArity := " + sequence(map(integer, c_data["arity"]), indent="    "),
        "",
        "def normalized : Snapshot where",
        "  states := " + sequence(map(str, lean["states"]), array=True, indent="    "),
        "  rules := " + sequence(map(rule_id, lean["rules"]), array=True, indent="    "),
        "  symbols := " + sequence(map(symbol, lean["symbols"]), array=True, indent="    "),
        "  fallback := " + sequence((f"({quoted(a)}, {quoted(b)})" for a, b in lean["fallback"]),
                                    indent="    "),
        "  wildcard := " + option(lean["wildcard"], quoted),
        "  logicalStateCount := " + str(lean["logicalStateCount"]),
        "  rows := " + sequence((f"normalized{i}" for i in range(len(sparse_chunks))), indent="    "),
        "", f"end {NAMESPACE}.{profile}", "",
    ])
    return "\n".join(lines), len(packed_chunks)


def lean_proof(profile, count):
    grammar = f"Profile.{profile.lower()}.grammar"
    lines = [
        "module",
        f"public import {NAMESPACE}.Defs",
        "",
        "/- Generated by tools/sqlite-lemon/emit-control.py. -/",
        f"namespace {NAMESPACE}.{profile}", "",
        "open Silmaril.Formats.Lemon.Table.Runtime.Emitted", "",
        "set_option maxRecDepth 8192", "",
    ]
    for index in range(count):
        lines.extend([
            f"private theorem chunk{index} :",
            f"    packed{index}.mapM source.decodeRow = some normalized{index} := by",
            "  decide +kernel", "",
        ])
    lines.extend([
        "public theorem rows_eq :",
        "    source.rows.mapM (·.mapM source.decodeRow) = some normalized.rows := by",
        "  change List.mapM (fun rows => rows.mapM source.decodeRow)",
        "    " + sequence((f"packed{i}" for i in range(count)), indent="      ") + " = _",
        "  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,",
        "    Option.bind_some,",
    ])
    for index in range(0, count, 8):
        group = ", ".join(f"chunk{i}" for i in range(index, min(index + 8, count)))
        lines.append("    " + group + ("," if index + 8 < count else "]"))
    lines.extend([
        "  rfl", "",
        f"public theorem ruleShapes : source.ruleShapes = productionShapes {grammar}.rules := by",
        "  decide +kernel", "",
        "public theorem fallbackUnique : (normalized.fallback.map Prod.fst).Nodup := by",
        "  decide +kernel", "",
        "private theorem canonical_checked :",
        "    (source.snapshot normalized.logicalStateCount normalized.rows).canonical =",
        "      normalized.canonical := by",
        "  have fallbackEq : (source.snapshot normalized.logicalStateCount normalized.rows).canonical.fallback =",
        "      normalized.canonical.fallback := by decide +kernel",
        "  exact congrArg (fun fallback => { normalized with fallback }) fallbackEq", "",
        "public theorem table_eq :",
        f"    source.pushTable normalized.logicalStateCount {grammar} =",
        f"      some (normalized.pushTable {grammar}) := by",
        "  simp only [PackedSource.pushTable, ite_eq_left ruleShapes, rows_eq,",
        "    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Snapshot.pushTable, canonical_checked]",
        "",
        f"end {NAMESPACE}.{profile}", "",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=("default", "extended"))
    parser.add_argument("parse_c", type=Path)
    parser.add_argument("normalized", type=Path)
    parser.add_argument("--write", type=Path, metavar="ROOT")
    args = parser.parse_args()
    c_data = read_emitted(args.parse_c)
    lean = json.loads(args.normalized.read_text())
    profile = args.profile.capitalize()
    definitions, count = lean_source(profile, c_data, lean)
    for path, contents in (
        (DEFS / profile / "Defs.lean", definitions),
        (PROOFS / f"{profile}.lean", lean_proof(profile, count)),
    ):
        if args.write is not None:
            target = args.write / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(contents)
        else:
            require((ROOT / path).read_text() == contents, f"stale {path}")
    print(f"{args.profile}: emitted C data and normalized Lean rows reproduced")


if __name__ == "__main__":
    main()
