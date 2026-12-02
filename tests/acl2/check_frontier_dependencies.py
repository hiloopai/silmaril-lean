#!/usr/bin/env python3
"""Reject mutations of the pinned immediate step frontier audit."""

from copy import deepcopy
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
import check_sib_predicate as sib
from check_frontier_dependencies import AUDIT, check, encode, read_audit, root_selection


def reject(action, diagnostic):
    try:
        action()
    except (KeyError, TypeError, ValueError) as error:
        if diagnostic in str(error):
            return
        raise AssertionError(f"expected {diagnostic!r}, got {error}") from error
    raise AssertionError(f"mutation accepted, expected {diagnostic!r}")


def main():
    selection, book_sha = root_selection()
    original = read_audit(AUDIT.read_bytes(), selection, book_sha)
    indices = {row["id"][2]: i for i, row in enumerate(original["roots"])}
    prefixes = indices["GET-PREFIXES"]
    ms_write = indices["!MS"]
    adr = indices["PREFIXES->ADR$INLINE"]
    cases = [
        ("selector exclusion", ("excluded", 1, 1), 4, "wrong covered frontier"),
        ("root package", ("roots", adr, "id", 1), "ACL2", "wrong audited frontier"),
        ("call arity", ("roots", adr, "calls", 0, 1), 9, "world arity mismatch"),
        ("logical wrapper edge", ("roots", ms_write, "calls"), [], "lacks its direct logical call"),
        ("wrapper classification", ("roots", ms_write, "category"), "opaque-machine", "wrong frontier category"),
        ("self recursion", ("roots", prefixes, "recursive_clique"), [], "self-call without recursive metadata"),
        ("body witness", ("roots", adr, "body_sha256"), "0" * 64, None),
    ]
    for label, path, value, message in cases:
        changed = deepcopy(original)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value
        parent[path[-1]] = value
        if message:
            reject(lambda: check(changed, selection, book_sha), message)
        reject(lambda: read_audit(encode(changed), selection, book_sha), "differs from the pinned export")
        print(f"Rejected {label}")


def test_sib():
    original = sib.read_pinned(sib.FIXTURE.read_bytes())
    assert sib.SOURCE.read_text(encoding="utf-8") == sib.generate(original)
    cases = [
        ("predicate package", ("definitions", 0, 0, 0, 1), "ACL2", "SIB declaration identity"),
        ("predicate arity", ("definitions", 0, 0, 1), 1, "wrong formal arity"),
        ("address flag binder", ("definitions", 0, 1, 0, 1, 2, 2), "WRONG-FLAG", "X86-DECODE-SIB-P"),
        ("mod offset", ("definitions", 1, 1, 0, 2, 3, 1), 5, "MODR/M->MOD$INLINE"),
        ("r/m width", ("definitions", 2, 1, 0, 2, 2, 1), 2, "MODR/M->R/M$INLINE"),
        ("byte fix width", ("definitions", 3, 1, 1, 1), 16, "MODR/M-FIX$INLINE"),
    ]
    for label, path, value, diagnostic in cases:
        changed = deepcopy(original)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(lambda: sib.check(changed), diagnostic)
        reject(lambda: sib.read_pinned(json.dumps(changed).encode()), "SIB fixture digest")
        print(f"Rejected SIB {label} mutation")


if __name__ == "__main__":
    main()
    test_sib()
