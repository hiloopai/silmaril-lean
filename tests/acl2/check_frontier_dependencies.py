#!/usr/bin/env python3
"""Reject mutations of the pinned immediate step frontier audit."""

from copy import deepcopy
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
import check_sib_predicate as sib
import check_packed_prefix_setters as packed
import check_address_size as address_size
import check_operation_mode as operation_mode
import check_read_ip as read_ip
import check_add_ip as add_ip
import check_opcode_modrm as opcode_modrm
import check_peripheral_counter as peripheral_counter
import check_peripheral_write as peripheral_write
import check_peripheral_clock as peripheral_clock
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


def check_source_mutations(export, cases, label, fixture_error):
    original = export.read_pinned(export.FIXTURE.read_bytes())
    assert export.SOURCE.read_text(encoding="utf-8") == export.generate(original)
    for mutation, path, value, diagnostic in cases:
        changed = deepcopy(original)
        parent = changed
        for index in path[:-1]:
            parent = parent[index]
        assert parent[path[-1]] != value, mutation
        parent[path[-1]] = value
        reject(lambda: export.check(changed), diagnostic)
        reject(lambda: export.read_pinned(json.dumps(changed).encode()), fixture_error)
        print(f"Rejected {label} {mutation} mutation")


def test_sib():
    check_source_mutations(sib, [
        ("predicate package", ("definitions", 0, 0, 0, 1), "ACL2", "SIB declaration identity"),
        ("predicate arity", ("definitions", 0, 0, 1), 1, "wrong formal arity"),
        ("address flag binder", ("definitions", 0, 1, 0, 1, 2, 2), "WRONG-FLAG", "X86-DECODE-SIB-P"),
        ("mod offset", ("definitions", 1, 1, 0, 2, 3, 1), 5, "MODR/M->MOD$INLINE"),
        ("r/m width", ("definitions", 2, 1, 0, 2, 2, 1), 2, "MODR/M->R/M$INLINE"),
        ("byte fix width", ("definitions", 3, 1, 1, 1), 16, "MODR/M-FIX$INLINE"),
    ], "SIB", "SIB fixture digest")


def test_packed_setters():
    check_source_mutations(packed, [
        ("package", ("definitions", 0, 0, 0, 1), "ACL2", "packed setter identity"),
        ("EVEX byte 0 offset", ("definitions", 0, 1, 0, 2, 0, 2, 4, 1), 8, "!EVEX-PREFIXES->BYTE0$INLINE"),
        ("EVEX byte 1 width", ("definitions", 1, 1, 0, 2, 0, 2, 3, 1), 7, "!EVEX-PREFIXES->BYTE1$INLINE"),
        ("VEX byte 0 input fix", ("definitions", 2, 1, 1, 0, 2), "16BITS-FIX", "!VEX-PREFIXES->BYTE0$INLINE"),
        ("VEX byte 1 container fix", ("definitions", 3, 1, 0, 2, 1, 0, 2), "EVEX-PREFIXES-FIX$INLINE", "!VEX-PREFIXES->BYTE1$INLINE"),
        ("incoming byte fix width", ("definitions", 4, 1, 1, 1), 7, "8BITS-FIX"),
        ("EVEX fix width", ("definitions", 5, 1, 1, 1), 24, "EVEX-PREFIXES-FIX$INLINE"),
        ("VEX fix width", ("definitions", 6, 1, 1, 1), 32, "VEX-PREFIXES-FIX$INLINE"),
        ("logical install integer fix", ("definitions", 7, 1, 1, 0, 2), "NFIX", "PART-INSTALL-WIDTH-LOW$INLINE"),
        ("logical mask subtraction", ("definitions", 8, 1, 1, 1), 1, "LOGMASK$INLINE"),
    ], "packed setter", "packed setter fixture digest")


def test_address_size():
    check_source_mutations(address_size, [
        ("selector package", ("definitions", 0, 0, 0, 1), "ACL2", "address-size declaration identity"),
        ("mode case literal", ("definitions", 0, 1, 1, 2, 1), 1, "SELECT-ADDRESS-SIZE$INLINE"),
        ("CS read index", ("definitions", 0, 1, 3, 1, 1, 1), 2, "SELECT-ADDRESS-SIZE$INLINE"),
        ("override binder", ("definitions", 0, 1, 3, 0, 1, 1, 2), "OTHER", "SELECT-ADDRESS-SIZE$INLINE"),
        ("reader logical target", ("definitions", 1, 1, 0, 2), "SEG-HIDDEN-LIMITI$A", "SEG-HIDDEN-ATTRI"),
        ("XR field key", ("definitions", 2, 1, 1, 1, 2), "SEG-HIDDEN-LIMIT", "SEG-HIDDEN-ATTRI$A"),
        ("D bit offset", ("definitions", 3, 1, 0, 2, 3, 1), 9, "ATTRIBUTESBITS->D$INLINE"),
        ("descriptor fix width", ("definitions", 4, 1, 1, 1), 8, "ATTRIBUTESBITS-FIX"),
    ], "address-size", "address-size fixture digest")


def test_operation_mode():
    check_source_mutations(operation_mode, [
        ("mode package", ("definitions", 0, 0, 0, 1), "ACL2", "operation-mode declaration identity"),
        ("compatibility literal", ("definitions", 0, 1, 0, 2, 3, 1), 2, "X86-OPERATION-MODE"),
        ("EFER index", ("definitions", 1, 1, 1, 1, 1, 1), 1, "64-BIT-MODEP"),
        ("CS index", ("definitions", 1, 1, 0, 2, 0, 2, 1, 1, 1), 0, "64-BIT-MODEP"),
        ("MSRI target", ("definitions", 2, 1, 0, 2), "SEG-HIDDEN-ATTRI$A", "MSRI"),
        ("XR field key", ("definitions", 3, 1, 1, 1, 2), "MS", "MSRI$A"),
        ("N12 width", ("definitions", 4, 1, 1, 1), 16, "N12$INLINE"),
        ("CS.L offset", ("definitions", 5, 1, 0, 2, 3, 1), 10, "ATTRIBUTESBITS->L$INLINE"),
        ("LMA offset", ("definitions", 6, 1, 0, 2, 3, 1), 8, "IA32_EFERBITS->LMA$INLINE"),
        ("EFER fix width", ("definitions", 7, 1, 1, 1), 64, "IA32_EFERBITS-FIX$INLINE"),
    ], "operation-mode", "operation-mode fixture digest")


def test_read_ip():
    check_source_mutations(read_ip, [
        ("query package", ("definitions", 0, 0, 0, 1), "ACL2", "READ-*IP declaration identity"),
        ("64-bit mode literal", ("definitions", 0, 1, 0, 2, 1, 2, 1), 2, "READ-*IP$INLINE"),
        ("compatibility literal", ("definitions", 0, 1, 0, 2, 3, 1, 2, 1), 2, "READ-*IP$INLINE"),
        ("CS read index", ("definitions", 0, 1, 0, 2, 3, 2, 1, 1, 1), 0, "READ-*IP$INLINE"),
        ("RIP target", ("definitions", 0, 1, 1, 0, 2), "MS", "READ-*IP$INLINE"),
        ("wide branch target", ("definitions", 0, 1, 0, 2, 3, 2, 0, 2, 0, 2, 2, 0, 2),
         "N16$INLINE", "READ-*IP$INLINE"),
        ("N16 width", ("definitions", 1, 1, 1, 1), 32, "N16$INLINE"),
        ("N32 width", ("definitions", 2, 1, 1, 1), 16, "N32$INLINE"),
    ], "READ-*IP", "READ-*IP fixture digest")


def test_add_ip():
    check_source_mutations(add_ip, [
        ("query package", ("definitions", 0, 0, 0, 1), "ACL2", "ADD-TO-*IP declaration identity"),
        ("quoted result tail", ("definitions", 0, 1, 0, 2, 2, 3, 2, 1), [1], "ADD-TO-*IP$INLINE"),
        ("segment limit width", ("definitions", 0, 1, 0, 2, 3, 2, 1, 1, 1), 16, "ADD-TO-*IP$INLINE"),
        ("CS limit index", ("definitions", 0, 1, 0, 2, 3, 2, 1, 2, 1, 1), 0, "ADD-TO-*IP$INLINE"),
        ("canonical width", ("definitions", 1, 1, 1, 1), 64, "CANONICAL-ADDRESS-P$INLINE"),
        ("XR field key", ("definitions", 3, 1, 1, 1, 2), "SEG-HIDDEN-ATTR", "SEG-HIDDEN-LIMITI$A"),
        ("power base", ("definitions", 4, 1, 2, 2, 1, 1, 1), 3, "SIGNED-BYTE-P"),
        ("power predecessor", ("definitions", 4, 1, 2, 2, 1, 2, 1, 1), 1, "SIGNED-BYTE-P"),
    ], "ADD-TO-*IP", "ADD-TO-*IP fixture digest")


def test_opcode_modrm():
    check_source_mutations(opcode_modrm, [
        ("query package", ("definitions", 0, 0, 0, 1), "ACL2", "ModR/M declaration identity"),
        ("mode constant", ("definitions", 0, 1, 1, 2, 1), 1, "ONE-BYTE-OPCODE-MODR/M-P$INLINE"),
        ("64-bit table entry", ("definitions", 1, 1, 2, 1, 1), [0], "64-BIT-MODE"),
        ("32-bit table default", ("definitions", 2, 1, 2, 1, 0, 6), ["symbol", "COMMON-LISP", "NIL"], "32-BIT-MODE"),
        ("lookup key", ("definitions", 1, 1, 3, 2), "OTHER", "64-BIT-MODE"),
        ("reserved header key", ("definitions", 3, 1, 1, 1, 1, 2, 1, 2), "DEFAULT", "AREF1"),
        ("native sweep entry", ("byte_sweeps", 0, 4, 2), "T", "native sweep"),
    ], "one-byte ModR/M", "ModR/M fixture digest")


def test_peripheral_counter():
    check_source_mutations(peripheral_counter, [
        ("peripheral early branch", ("definitions", 0, 1, 0, 2, 1, 0, 2), "FAULT", "X86-EXEC-PERIPHERALS"),
        ("counter projection key", ("definitions", 2, 1, 1, 1, 2), "LAST-CLOCK-EVENT", "TIME-STAMP-COUNTER$A"),
        ("writer state binder", ("definitions", 4, 1, 4, 2), "X86", "!TIME-STAMP-COUNTER$A"),
        ("narrowing width", ("definitions", 5, 1, 1, 1), 32, "N64$INLINE"),
        ("storage fix", ("fix_case", 2, 0, 2), "IFIX", "timestamp selected fix"),
    ], "timestamp", "timestamp fixture digest")


def test_peripheral_write():
    check_source_mutations(peripheral_write, [
        ("timestamp provenance", ("counter_sha256",), "0" * 64, "pinned timestamp phase"),
        ("physical view test", ("definitions", 0, 1, 0, 2, 1, 1, 0, 2), "FAULT", "WM-LOW-64"),
        ("byte width", ("definitions", 1, 1, 2, 0, 2, 1, 2, 1), 16, "WM-LOW-32$INLINE"),
        ("persistent key", ("definitions", 3, 1, 1, 1, 2), "APP-VIEW", "!MEMI$A"),
        ("byte input fix", ("fix_case", 2, 2, 0, 2), "NFIX", "memory byte fix"),
    ], "peripheral write", "physical write fixture digest")


def test_peripheral_clock():
    check_source_mutations(peripheral_clock, [
        ("physical provenance", ("physical_sha256",), "0" * 64, "pinned physical-write phase"),
        ("elapsed threshold", ("projections", 0, 0, 2, 1, 1, 1, 1, 1), 99999, "clock and prefix projections"),
        ("interrupt record", ("projections", 0, 0, 2, 1, 2, 0, 2, 1, 1, 1, 1), 33, "clock and prefix projections"),
        ("flags fix width", ("definitions", 11, 1, 1, 1), 64, "RFLAGSBITS-FIX$INLINE"),
        ("clock count fix", ("fix_cases", 0, 2, 0, 2), "IFIX", "LAST-CLOCK-EVENT selected fix"),
    ], "peripheral clock", "clock fixture digest")


if __name__ == "__main__":
    main()
    test_sib()
    test_packed_setters()
    test_address_size()
    test_operation_mode()
    test_read_ip()
    test_add_ip()
    test_opcode_modrm()
    test_peripheral_counter()
    test_peripheral_write()
    test_peripheral_clock()
