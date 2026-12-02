#!/usr/bin/env python3
"""Check the pinned X86 schema, proof projection, and rejection of schema mutations."""

from copy import deepcopy
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
import check_app_view as app_view
import check_app_view_reader as reader
import check_boolean_readers as boolean_readers
import check_inhibit_writer as inhibit_writer
import check_ms_writer as ms_writer
import check_rip_reader as rip_reader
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


def test_app_view_reader():
    rows = reader.pinned_rows()
    assert reader.SOURCE.read_text(encoding="utf-8") == reader.generate(rows)
    by_name = {row[0][2]: i for i, row in enumerate(rows)}
    mutations = [
        ("record fix removal", "X86REC-GET", (2, 2, 1), rows[by_name["X86REC-GET"]][1][1]),
        ("recursive lookup package", "X86REC-GET1", (2, 3, 3, 0, 1), "ACL2"),
        ("default dispatch fallback", "X86-ELEM-DEFAULT-TOP", (2, 0, 2), "X86-ELEM-P"),
        ("entry predicate", "X86REC-P1", (2, 1, 0, 2), "CONSP"),
        ("Boolean fix false branch", "BOOL-FIX$INLINE", (2, 3, 1), TRUTH),
    ]
    for label, spelling, path, value in mutations:
        changed = deepcopy(rows)
        parent = changed[by_name[spelling]]
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(lambda data: reader.check_rows(data, rows), changed, spelling)
        print(f"Rejected pinned APP-VIEW reader {label} mutation")

    wrong_scope = deepcopy(rows)
    wrong_scope[by_name["APP-VIEW"]][2][1] = sym("ACL2", "UNBOUND")
    reject(reader.generate, wrong_scope, "unbound variable")
    wrong_arity = deepcopy(rows)
    wrong_arity[by_name["APP-VIEW"]][2].append(wrong_arity[by_name["APP-VIEW"]][2][1])
    reject(reader.generate, wrong_arity, "unexpected helper call")
    print("Rejected APP-VIEW reader lexical scope and call arity mutations")


def test_boolean_readers():
    data = boolean_readers.FIXTURE.read_bytes()
    document = json.loads(data)
    generated = boolean_readers.render_pinned()
    assert boolean_readers.SOURCE.read_text(encoding="utf-8") == generated
    mutations = [
        ("logical tuple", ("readers", 0, 1, 1), sym("X86ISA", "ENABLE-PERIPHERALS$C"), "reader DEFABSSTOBJ tuple"),
        ("scalar key", ("readers", 0, 3, 1, 1, 1, 1), sym("KEYWORD", "HANDLE-EXCEPTIONS"), "logical body"),
        ("scalar index", ("readers", 1, 3, 1, 1, 2, 1), 0, "logical body"),
        ("input stobj", ("readers", 1, 3, 0, 0, 3, 0), NIL, "signature"),
        ("writer guard", ("readers", 1, 3, 3, 2, 0), sym("COMMON-LISP", "NOT"), "guard"),
        ("fix call", ("readers", 0, 4, 2, 0), sym("ACL2", "NFIX"), "fix body"),
        ("off-guard result", ("samples", 8, 2), NIL, "fix observations"),
    ]
    for label, path, value, expected in mutations:
        changed = deepcopy(document)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(boolean_readers.check, changed, expected)
        reject(boolean_readers.read_pinned, json.dumps(changed).encode(), "fixture digest")
        print(f"Rejected persistent Boolean reader {label} mutation")


def test_inhibit_reader():
    data = boolean_readers.INHIBIT_FIXTURE.read_bytes()
    document = json.loads(data)
    mutations = [
        ("read key", ("inhibit", 3, 1, 1, 1, 1), sym("KEYWORD", "APP-VIEW"), "logical body"),
        ("write index", ("inhibit", 3, 3, 1, 2, 1), 0, "logical body"),
        ("fix branch", ("inhibit", 4, 2, 0), sym("ACL2", "NFIX"), "fix body"),
        ("setter recursion", ("set_entries", 1, 3, 3, 2, 3, 0, 2), "CAR", "X86REC-SET1 body"),
        ("setter guard", ("set_entries", 2, 0, 2), "X86REC-P", "X86REC-SET1 body"),
        ("malformed fallback", ("inhibit_samples", 4, 2), TRUTH, "reader observations"),
    ]
    for label, path, value, expected in mutations:
        changed = deepcopy(document)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(boolean_readers.check_inhibit, changed, expected)
        reject(boolean_readers.read_inhibit_pinned, json.dumps(changed).encode(), "fixture digest")
        print(f"Rejected inhibit reader {label} mutation")


def test_inhibit_writer():
    data = inhibit_writer.FIXTURE.read_bytes()
    document = inhibit_writer.read_pinned(data)
    generated = inhibit_writer.generate(document)
    assert inhibit_writer.SOURCE.read_text(encoding="utf-8") == generated
    mutations = [
        ("wrapper target", (0, 1, 0, 2), "!APP-VIEW$A"),
        ("scalar index", (1, 1, 2, 1), 0),
        ("key construction", (2, 1, 1, 0, 2), "CDR"),
        ("repair call", (3, 1, 1, 0, 2), "X86REC-P"),
        ("fix lift", (4, 1, 1, 0, 2), "CDR"),
    ]
    for label, path, value in mutations:
        changed = deepcopy(document)
        parent = changed["definitions"]
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(inhibit_writer.check, changed, "pinned inhibit writer bodies")
        reject(inhibit_writer.read_pinned, json.dumps(changed).encode(), "fixture digest")
        print(f"Rejected inhibit writer {label} mutation")


def test_ms_writer():
    data = ms_writer.FIXTURE.read_bytes()
    document = ms_writer.read_pinned(data)
    assert ms_writer.SOURCE.read_text(encoding="utf-8") == ms_writer.generate(document)
    mutations = [
        ("wrapper target", ("definitions", 0, 1, 0, 2), "!FAULT$A", "public MS writer body"),
        ("scalar key", ("definitions", 1, 1, 1, 1, 2), "FAULT", "logical MS writer body"),
        ("scalar index", ("definitions", 1, 1, 2, 1), 0, "logical MS writer body"),
        ("fix key", ("fix_first_arm", 1, 1, 2, 1, 2), "FAULT", "first element-fix arm"),
        ("fix result", ("fix_first_arm", 1, 2), [sym("ACL2", "BOOL-FIX$INLINE"), sym("ACL2", "X")],
         "first element-fix arm"),
    ]
    for label, path, value, expected in mutations:
        changed = deepcopy(document)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(ms_writer.check, changed, expected)
        reject(ms_writer.read_pinned, json.dumps(changed).encode(), "fixture digest")
        print(f"Rejected MS writer {label} mutation")


def test_rip_reader():
    data = rip_reader.FIXTURE.read_bytes()
    document = rip_reader.read_pinned(data)
    assert rip_reader.SOURCE.read_text(encoding="utf-8") == rip_reader.generate(document)
    mutations = [
        ("wrapper target", ("definitions", 0, 1, 0, 2), "MS$A", "public RIP body"),
        ("scalar key", ("definitions", 1, 1, 1, 1, 2), "MS", "logical RIP body"),
        ("scalar index", ("definitions", 1, 1, 2, 1), 0, "logical RIP body"),
        ("signed width", ("fix", 2, 1, 1), 64, "RIP fix body"),
        ("fix coercion", ("fix", 2, 2, 0, 2), "NFIX", "RIP fix body"),
    ]
    for label, path, value, expected in mutations:
        changed = deepcopy(document)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(rip_reader.check, changed, expected)
        reject(rip_reader.read_pinned, json.dumps(changed).encode(), "fixture digest")
        print(f"Rejected RIP reader {label} mutation")

    changed = deepcopy(document)
    changed["definitions"][2][1] = [sym("COMMON-LISP", "QUOTE"), 0]
    reject(rip_reader.check, changed, "pinned translated body for ('ACL2', 'LOGEXT')")
    print("Rejected RIP reader LOGEXT body mutation")


if __name__ == "__main__":
    main()
    test_app_view()
    test_app_view_reader()
    test_boolean_readers()
    test_inhibit_reader()
    test_inhibit_writer()
    test_ms_writer()
    test_rip_reader()
