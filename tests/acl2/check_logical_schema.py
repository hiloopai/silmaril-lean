#!/usr/bin/env python3
"""Check the pinned X86 schema, proof projection, and rejection of schema mutations."""

from copy import deepcopy
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
import check_app_view as app_view
from check_logical_schema import FIXTURE, NIL, SOURCE, TRUTH, check, read_pinned, render_source, sym


def reject(action, data, expected):
    try:
        action(data)
    except ValueError as error:
        assert expected in str(error), str(error)
    else:
        raise AssertionError(f"mutation accepted, expected {expected}")


def main():
    data = FIXTURE.read_bytes()
    document = json.loads(data)
    fields, projection = read_pinned(data)
    assert SOURCE.read_text(encoding="utf-8") == render_source(projection)
    row = {field["field"]: field["slot"] for field in fields}
    app = ("fields", row["APP-VIEW"])
    mem = ("fields", row["MEM"])
    rgf = ("fields", row["RGF"])
    mutations = [
        ("state constructor", ("interface", 8, 1), TRUTH, "logical constructor"),
        ("schema source digest", ("source_sha256", "projects/x86isa/machine/state.lisp"),
         "0" * 64, "schema source digest"),
        ("field order", ("fields", row["APP-VIEW"]), document["fields"][row["MARKING-VIEW"]],
         "field order"),
        ("field type", (*app, 0, 2, 1), sym("ACL2", "NATP"), "record rule differs"),
        ("foundation arity", (*app, 4, 2, 1), 2, "wrong formal arity"),
        ("abstract updater output", (*app, 5, 0, 4, 0), NIL, "unexpected stobj outputs"),
        ("existing array resize signature", (*rgf, 3, 4, 3, 1), NIL, "unexpected stobj inputs"),
        ("child accessor", (*mem, 6, 0, 0), sym("BIGMEM", "REPLACEMENT"), "child-object methods differ"),
        ("checked reader slot", ("selected", 0, 1, 1, 1), projection[0] + 1, "reader projection"),
        ("checked writer package", ("selected", 1, 1, 0, 1), "COMMON-LISP", "writer projection"),
        ("Boolean predicate", ("selected", 3, 1, 3, 2, 1), TRUTH, "logical BOOLEANP body"),
    ]
    for label, path, value, expected in mutations:
        changed = deepcopy(document)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(check, changed, expected)
        reject(read_pinned, json.dumps(changed).encode(), "differs from the pinned export")
        print(f"Rejected logical X86 schema {label} mutation")


def test_app_view():
    data = app_view.FIXTURE.read_bytes()
    document = json.loads(data)
    assert app_view.SOURCE.read_text(encoding="utf-8") == app_view.render_source(*app_view.read_pinned(data))
    mutations = [
        ("public foundation substitution", ("interface", 3, 1), app_view.x86("APP-VIEW$C"), "interface tuple"),
        ("persistent scalar index", ("definitions", 1, 1, 2, 1), 0, "logical body"),
        ("foundation correspondence side", ("corr_clause", 2, 2, 1), app_view.x86("X86$A"), "CORR clause"),
        ("writer guard", ("definitions", 3, 2, 0), sym("COMMON-LISP", "NOT"), "guard"),
        ("writer preservation", ("obligations", 4, 1, 1, 1, 0), app_view.x86("X86$CP"),
         "DEFABSSTOBJ obligations"),
        ("fix dispatcher", ("fix_case", 2, 0), sym("ACL2", "NFIX"), "fix case body"),
        ("zero truth convention", ("fix_samples", 2, 1), NIL, "fix observations"),
        ("typed persistent entry", ("read_samples", 4, 3), NIL, "reader observations"),
    ]
    for label, path, value, expected in mutations:
        changed = deepcopy(document)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(app_view.check, changed, expected)
        reject(app_view.read_pinned, json.dumps(changed).encode(), "fixture digest")
        print(f"Rejected APP-VIEW {label} mutation")


if __name__ == "__main__":
    main()
    test_app_view()
