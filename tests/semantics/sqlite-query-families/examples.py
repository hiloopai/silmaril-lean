"""Replay the two sets of SQLite 3.54.1 examples through check.py --examples.

families.expected lists the steps and answers. plans.expected maps step names
to SQL, opcodes and optional query plan details. Plans are observations of
this build (lang_explain.html 348–365). Keep the original statements intact.
"""
from contextlib import contextmanager
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).parent
TYPES = {int: "integer", float: "real", type(None): "null"}


def check(label, actual, expected):
    # Distinguish 7 and 7.0 even though Python considers them equal.
    if repr(actual) != repr(expected):
        raise SystemExit(f"{label}: expected {expected!r}, got {actual!r}")


def expected(name, separator):
    rows = {}
    for line in (HERE / name).read_text().splitlines():
        if line and not line.startswith("#"):
            key, *fields = line.split(separator)
            if key in rows:
                raise SystemExit(f"{name}: repeated {key}")
            rows[key] = fields
    return rows


def blocks(source):
    cases = []
    for line in source.splitlines():
        if line.startswith("-- case "):
            cases.append([line[8:], []])
        elif line and not line.startswith("--"):
            if not cases:
                raise SystemExit(f"SQL outside a case: {line}")
            cases[-1][1].append(line)
    return cases


def commands(case, lines, steps, plans, explain):
    """Check every original SQL line before interleaving the probes."""
    inventory = []
    for step in steps:
        key, _, value = step.partition("=")
        sql, ops, *details = plans[key]
        if explain:
            if details:
                inventory.append(("EXPLAIN QUERY PLAN " + sql, "EQP", details))
            inventory.append(("EXPLAIN " + sql, "VM", ops.split()))
        inventory.append((sql, "rows", json.loads(value) if value else []))
    check(case + " SQL", lines, [sql for sql, _, _ in inventory])

    for sql, (_, kind, answer) in zip(lines, inventory, strict=True):
        if sql.startswith("INSERT "):
            yield sql, "rows", []
            yield "SELECT changes();", "changes", [[answer]]
        else:
            yield sql, kind, answer
        if sql.startswith("SELECT "):
            # Fixed projections in these files have no nested commas.
            # lang_corefunc.html 268–273, 723–725 and addition.sql 37–40.
            projection = re.match(r"SELECT (?:DISTINCT )?(.+?)(?: FROM |;)", sql)[1]
            probes = ",".join(f"typeof({c.strip()})" for c in projection.split(","))
            typed = [row + [TYPES[type(v)] for v in row] for row in answer]
            yield sql.replace(projection, projection + "," + probes, 1), "types", typed
            if case == "A10":
                yield "SELECT (9223372036854775807+1)=9223372036854775808.0;", "equality", [[1]]


def execute(corpus, script):
    # Echo separates empty reads too. Continue past I02's duplicate INSERT.
    # inmemorydb.html 138–143, cli.html 363, 1735–1751, eqp.html 168–181.
    result = subprocess.run(
        [corpus / "sqlite3", "-batch", "-init", "/dev/null", "-cmd", ".explain off",
         "-json", "-echo", ":memory:"],
        env=os.environ | {"LD_PRELOAD": str(corpus / "libsqlite3.so")},
        input="".join(sql + "\n" for sql, _, _ in script),
        text=True, capture_output=True, timeout=20)
    frames = []
    for line in result.stdout.splitlines():
        if line.startswith(("CREATE ", "INSERT ", "SELECT ", "BEGIN;", "ROLLBACK;", "EXPLAIN ")):
            frames.append((line, []))
        elif frames:
            frames[-1][1].append(line)
        else:
            raise SystemExit(f"Unexpected SQLite output before first echo: {line}")
    return result.returncode, result.stderr, [
        (sql, json.loads("".join(data)) if data else []) for sql, data in frames]


def program(label, rows, ops):
    # sqlite3.c 89941–89966 and 94754–94760. Compare every address and opcode,
    # including repetitions. A bracketed list checks operands starting at P1.
    check(label + " addresses", [r["addr"] for r in rows], list(range(len(ops))))
    for addr, (row, token) in enumerate(zip(rows, ops, strict=True)):
        check(label + " fields", list(row), "addr opcode p1 p2 p3 p4 p5 comment".split())
        name, _, args = token.partition("[")
        check(f"{label} opcode {addr}", row["opcode"], name)
        if args:
            wanted = json.loads("[" + args)
            check(f"{label} {name} at {addr}", [row[f"p{i+1}"] for i in range(len(wanted))], wanted)


def compare(case, script, result):
    status, stderr, frames = result
    # Exact error wording observed on the pin. See plans.sql 116–134,
    # sqlite3.c 97611–97617 and 132368–132385, lang_conflict.html 227–235.
    message = ""
    if case == "I02":
        line = next(i for i, (sql, _, _) in enumerate(script, 1) if sql == "INSERT INTO t VALUES(1,9);")
        message = f"Error near line {line}: UNIQUE constraint failed: t.id\n"
    check(case + " exit", status, int(bool(message)))
    check(case + " stderr", stderr, message)
    check(case + " echoes", [sql for sql, _ in frames], [sql for sql, _, _ in script])
    for i, ((sql, kind, want), (_, rows)) in enumerate(zip(script, frames, strict=True), 1):
        label = f"{case}.{i} {kind}"
        if kind == "VM":
            program(label, rows, want)
        elif kind == "EQP":
            # All observed nodes are children of the root (eqp.html 168–174).
            for row in rows:
                check(label + " fields", list(row), ["id", "parent", "notused", "detail"])
            ids = [r["id"] for r in rows]
            check(label + " unique IDs", len({i for i in ids if type(i) is int and i > 0}), len(want))
            check(label + " parents", [r["parent"] for r in rows], [0] * len(want))
            check(label + " details", [r["detail"] for r in rows], want)
        else:
            # lang_select.html 11427–11434 and 15911–15915. Keep whole rows,
            # including duplicate copies, in both bare and typed results.
            values = [list(row.values()) for row in rows]
            if " ORDER BY " not in sql:
                values, want = sorted(values, key=repr), sorted(want, key=repr)
            check(label, values, want)


def run(corpus, mutation_control):
    plans = expected("plans.expected", " | ")
    cases = expected("families.expected", None)
    check("case count", len(cases), 31)
    check("statement keys", sorted({s.split("=")[0] for steps in cases.values() for s in steps}),
          sorted(plans))
    saved = {}
    for name, names in [("families.sql", list(cases)[14:30]), ("plans.sql", list(cases))]:
        inputs = blocks((HERE / name).read_text())
        check(name + " IDs", [case for case, _ in inputs], names)
        for case, lines in inputs:
            script = list(commands(case, lines, cases[case], plans, name == "plans.sql"))
            result = execute(corpus, script)
            compare(case, script, result)
            if mutation_control:
                saved[case] = script, result
        print(f"{name} matched {len(inputs)} cases, {sum(len(lines) for _, lines in inputs)} statements")
    if mutation_control:
        controls(saved, cases, plans)


def controls(saved, cases, plans):
    rejected = []

    @contextmanager
    def reject(label):
        try:
            yield
        except SystemExit as error:
            if not str(error).startswith(label + ": expected "):
                raise
            rejected.append(label)
        else:
            raise SystemExit(f"Missed mutation at {label}")

    # Substitute one setup statement, then a complete EXPLAIN/SELECT pair
    # with the same answer. Neither edit changes the number of statements.
    lines = dict(blocks((HERE / "families.sql").read_text()))["order-shuffled"]
    lines[1] = plans["seed"][0]
    with reject("order-shuffled SQL"):
        list(commands("order-shuffled", lines, cases["order-shuffled"], plans, False))
    with reject("A01 SQL"):
        list(commands("A01", ["EXPLAIN SELECT 2;", "SELECT 2;"], cases["A01"], plans, True))

    # Alter copies from plans.sql. Frame numbers count the interleaved probes.
    @contextmanager
    def alter(case, number, reason):
        script, result = saved[case]
        status, stderr, frames = deepcopy(result)
        yield frames[number - 1][1]
        with reject(f"{case}.{number} {reason}"):
            compare(case, script, (status, stderr, frames))

    for case, number in [("W01", 8), ("I02", 23)]:  # Empty read and post-error read
        script, (status, stderr, frames) = saved[case]
        with reject(case + " echoes"):
            compare(case, script, (status, stderr, frames[:number-1] + frames[number:]))
    script, (status, stderr, frames) = saved["I02"]
    with reject("I02 exit"):
        compare("I02", script, (0, stderr, frames))
    with reject("I02 stderr"):
        compare("I02", script, (status, "", frames))
    with alter("I02", 16, "changes") as rows:
        rows[0]["changes()"] = 1
    with alter("join-duplicates", 13, "rows") as rows:
        rows.pop()
    with alter("order-shuffled", 8, "rows") as rows:
        rows.reverse()
    with alter("A01", 2, "rows") as rows:
        rows[0]["1+1"] = 2.0
    with alter("A01", 3, "types") as rows:
        rows[0]["typeof(1+1)"] = "real"
    with alter("join-duplicates", 12, "VM opcode 24") as ops:
        ops[24]["opcode"] = "Prev"
    with alter("A01", 1, "VM opcode 1") as ops:
        ops[1]["opcode"], ops[2]["opcode"] = ops[2]["opcode"], ops[1]["opcode"]
    with alter("collation", 4, "VM Eq at 2") as ops:
        ops[2]["p4"] = "BINARY-8"
    with alter("rollback-empty", 16, "VM AutoCommit at 1") as ops:
        ops[1]["p2"] = 0
    with alter("A10", 1, "VM Int64 at 4") as ops:
        ops[4]["p1"] = -2
    with alter("join-duplicates", 11, "EQP parents") as nodes:
        nodes[1]["parent"] = nodes[0]["id"]
    with alter("W01", 6, "EQP details") as nodes:
        nodes[0]["detail"] = "SCAN u"
    check("example controls", len(set(rejected)), 18)
    print(f"CONTROL {len(rejected)} altered copies rejected at " + ", ".join(rejected))
