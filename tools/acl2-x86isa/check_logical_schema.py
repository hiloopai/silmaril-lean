#!/usr/bin/env python3
"""Check the logical X86 field schema from the pinned, certified ACL2 world."""

import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_closure_dependencies import FIXTURE as CLOSURE, PIN as CLOSURE_PIN, read_graph
from check_dependencies import HEADER, ROOT, encode_symbol, require
from check_object_order import FIXTURE as ORDER, checked_source as checked_order, field_cases, field_type
from check_status_accessors import FIXTURE as STATUS, checked_source as checked_status, functions
from check_x86_run import NIL, QUOTE, TRUTH, formals, symbol
from export_dependencies import read_world
from inventory import digest

FIXTURE = ROOT / "corpus/acl2/x86-logical-schema/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Schema/Source.lean"
PIN = "33a7676848586fdedbd2ad0891ca73f17ae566fafc4fa47be849e27d45d76258"
STATE = "projects/x86isa/machine/state.lisp"
GENERATOR = "centaur/defrstobj2/defrstobj.lisp"
X86 = encode_symbol(("X86ISA", "X86"))
FOUNDATION = encode_symbol(("X86ISA", "X86$C"))
AUXILIARY = ("component-recognizer", "foundation-slot-read", "foundation-slot-write",
             "foundation-array-length", "foundation-array-resize")
ROLES = ("abstract-export", "logical-implementation", "foundation-implementation")
BOOLEAN = ("ACL2", "BOOLEANP")


def sym(package, name):
    return encode_symbol((package, name))


def quote(value):
    return [sym(*QUOTE), value]


def props(values):
    require(len(values) % 2 == 0, "malformed property list")
    result = {}
    for key, value in zip(values[::2], values[1::2]):
        package, name = symbol(key)
        require(package == "KEYWORD" and name not in result, f"invalid or duplicate property {name}")
        result[name] = value
    return result


def signature(row, count=None, inputs=None, outputs=None, owner=None):
    ident, arity, parameters, in_slots, out_slots, cls, stobj = row
    name = symbol(ident)
    require(type(arity) is int and arity == len(formals(parameters)), f"wrong formal arity for {name}")
    require(len([] if in_slots == NIL else in_slots) == arity and out_slots, f"wrong stobj signature for {name}")
    for value in [*([] if in_slots == NIL else in_slots), *out_slots, stobj]:
        symbol(value)
    require(symbol(cls) in {("KEYWORD", "COMMON-LISP-COMPLIANT"), ("KEYWORD", "IDEAL")},
            f"nonlogical symbol class for {name}")
    require(count is None or arity == count, f"unexpected arity for {name}")
    require(inputs is None or in_slots == inputs, f"unexpected stobj inputs for {name}")
    require(outputs is None or out_slots == outputs, f"unexpected stobj outputs for {name}")
    require(owner is None or stobj == owner, f"unexpected stobj owner for {name}")
    return name


def element_type(spec):
    """Return the existing record type tag and the missing positional feature."""
    if spec == TRUTH:
        return ".any", "unrestricted-object"
    if spec == sym("COMMON-LISP", "INTEGER"):
        return ".integer", None
    operator, argument = spec
    kind = symbol(operator)
    if kind == ("COMMON-LISP", "SATISFIES"):
        tag = {BOOLEAN: ".boolean", ("COMMON-LISP", "KEYWORDP"): ".keyword",
               ("ACL2", "NATP"): ".natural", ("X86ISA", "ENV-ALISTP"): ".environment",
               ("X86ISA", "TLBP"): ".tlb", ("X86ISA", "TTY-BUFFERP"): ".tty"}.get(symbol(argument))
        require(tag is not None, "unclassified SATISFIES predicate")
        return tag, None if tag == ".boolean" else "predicate-typed-scalar"
    require(kind in {("COMMON-LISP", "SIGNED-BYTE"), ("COMMON-LISP", "UNSIGNED-BYTE")}
            and type(argument) is int and argument > 0, "unclassified field type")
    return f".{'signed' if kind[1] == 'SIGNED-BYTE' else 'unsigned'} {argument}", "bounded-integer"


def distances(graph):
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    depths = {symbol(ident): 0 for ident, _ in graph["roots"]}
    pending = deque(depths)
    while pending:
        name = pending.popleft()
        for ident, _ in nodes[name].get("calls", []):
            callee = symbol(ident)
            if callee not in depths:
                depths[callee] = depths[name] + 1
                pending.append(callee)
    return nodes, depths


def operation(row, role, nodes, depths, proof="unproved"):
    ident, arity, _, inputs, outputs, cls, stobj = row
    name = signature(row)
    if name in nodes:
        node = nodes[name]
        require((arity, inputs, outputs, cls, stobj) ==
                (node["arity"], node["stobjs_in"], node["stobjs_out"], node["symbol_class"],
                 node["stobj_function"]), f"closure signature differs for {name}")
        if role in ROLES:
            require(role in node["x86_roles"], f"closure role differs for {name}")
    return {"role": role, "id": ident, "arity": arity, "distance": depths.get(name), "agreement": proof}


def check_field(row, slot, nodes, depths, order, checked_readers):
    decl, key, foundation, auxiliary, readers, writers, children = row
    name = symbol(decl[0])
    require(name[0] == "X86ISA" and key == sym("KEYWORD", name[1]), "field and native key differ")
    field = props(decl[1:])
    require("TYPE" in field and "INITIALLY" in field and field.get("RESIZABLE", NIL) == NIL,
            f"missing type or initializer, or resizable field {name}")
    kind = field["TYPE"]
    array = isinstance(kind[0], list) and symbol(kind[0]) == ("COMMON-LISP", "ARRAY")
    if array:
        _, element, size = kind
        require(len(size) == 1 and type(size[0]) is int and size[0] >= 0, "invalid fixed array length")
    else:
        element, size = kind, [None]
    tag, missing = element_type(element)
    child = field.get("CHILD-STOBJ")
    require(not array or tag != ".boolean", "Boolean arrays are outside the positional extension")
    require(tag != ".boolean" or field["INITIALLY"] in (NIL, TRUTH), "invalid Boolean initializer")
    require(tag != ".integer" or type(field["INITIALLY"]) is int, "invalid integer initializer")
    require((tag, quote(field["INITIALLY"])) == order[name[1]], f"record rule differs for {name}")
    concrete = props(foundation[1:])
    if child:
        require(array and concrete["TYPE"] == child and len(children) == 2,
                "child-object foundation layout differs")
        require([entry[0] for entry in children] == [field["CHILD-ACCESSOR"], field["CHILD-UPDATER"]],
                "child-object methods differ")
        missing = "child-stobj"
    else:
        require((concrete["TYPE"], concrete["INITIALLY"], children) == (kind, field["INITIALLY"], NIL),
                "ordinary foundation field differs")
    require(len(auxiliary) == 5 and len(readers) == 3 and len(writers) == 3, "incomplete method roles")
    pred, read, write, length, resize = auxiliary
    signature(pred, 1, [NIL], [NIL], FOUNDATION)
    slot_arity = 1 + int(array and not child)
    signature(read, slot_arity, [NIL] * (slot_arity - 1) + [FOUNDATION], [child or NIL], FOUNDATION)
    signature(write, slot_arity + 1, [child or NIL] + [NIL] * (slot_arity - 1) + [FOUNDATION],
              [FOUNDATION], FOUNDATION)
    if array and not child:
        signature(length, 1, [FOUNDATION], [NIL], FOUNDATION)
        signature(resize, 2, [NIL, FOUNDATION], [FOUNDATION], FOUNDATION)
    else:
        require(length == resize == NIL, "unexpected foundation length or resize declaration")
    for is_write, methods, underlying in [(False, readers, read), (True, writers, write)]:
        count = 1 + int(array) + int(is_write)
        require(len(methods) == 3, "incomplete method tuple")
        public, logic, concrete_method = methods
        signature(public, count, [NIL] * (count - 1) + [X86], [X86 if is_write else NIL], X86)
        signature(logic, count, [NIL] * count, [NIL], NIL)
        signature(concrete_method, count, [NIL] * (count - 1) + [FOUNDATION],
                  [FOUNDATION if is_write else NIL], NIL if child else FOUNDATION)
        require(child or underlying == concrete_method, "foundation method is at the wrong slot")
        explicit = field.get("UPDATER" if is_write else "ACCESSOR")
        require(explicit is None or public[0] == explicit, "explicit public operation name differs")
    if name[1] in checked_readers:
        require([entry[0] for entry in readers] == checked_readers[name[1]], "status reader tuple differs")
    proof = "checked-boolean-projection" if name[1] == "APP-VIEW" else "unproved"
    ops = [operation(row, role, nodes, depths, proof if i < 3 else "unproved")
           for i, (role, row) in enumerate(zip(AUXILIARY, auxiliary)) if row != NIL]
    for kind_name, methods in (("read", readers), ("write", writers)):
        for role, method in zip(ROLES, methods):
            agreement = "unproved"
            if kind_name == "read" and name[1] in checked_readers:
                agreement = "checked-status-reader"
            if role == ROLES[2] and name[1] == "APP-VIEW":
                agreement = proof
            ops.append({**operation(method, role, nodes, depths, agreement), "action": kind_name})
    if child:
        ops += [operation(method, role, nodes, depths) for role, method in
                zip(("child-read", "child-write"), children)]
    return {"field": name[1], "slot": slot, "element": tag, "capacity": size[0],
            "child_stobj": child, "initial": field["INITIALLY"], "fix": field.get("FIX"),
            "missing_positional_feature": missing, "operations": ops}


def check_projection(fields, bodies):
    index = next(i for i, row in enumerate(fields) if row[1] == sym("KEYWORD", "APP-VIEW"))
    target = fields[index]
    _, _, _, (pred, read, write, _, _), *_ = target
    initial = props(target[0][1:])["INITIALLY"]
    require(props(target[0][1:])["TYPE"] == [sym("COMMON-LISP", "SATISFIES"), sym(*BOOLEAN)],
            "APP-VIEW is not a Boolean field")
    (read_row, read_body), (write_row, write_body), (pred_row, pred_body), (bool_row, bool_body), (
        eq_row, eq_body) = bodies
    require([read_row, write_row, pred_row] == [read, write, pred], "selected projection signatures disagree")
    require(read_body == [sym("COMMON-LISP", "NTH"), quote(index), *read[2]],
            "unexpected foundation reader projection")
    require(write_body == [sym("ACL2", "UPDATE-NTH"), quote(index), *write[2]],
            "unexpected foundation writer projection")
    require(signature(bool_row, 1, [NIL], [NIL], NIL) == BOOLEAN
            and pred_body == [sym(*BOOLEAN), *pred[2]], "unexpected Boolean recognizer projection")
    x, = bool_row[2]
    eq = sym("COMMON-LISP", "EQ")
    require(signature(eq_row, 2, [NIL, NIL], [NIL], NIL) == symbol(eq)
            and eq_body == [sym("COMMON-LISP", "EQUAL"), *eq_row[2]], "unexpected logical EQ body")
    require(bool_body == [sym("COMMON-LISP", "IF"), [eq, x, quote(TRUTH)], quote(TRUTH),
                          [eq, x, quote(NIL)]], "unexpected logical BOOLEANP body")
    return index, initial == TRUTH


def check(document):
    require(all(document.get(k) == v for k, v in HEADER.items()), "unexpected certified world profile")
    require(document["closure_sha256"] == CLOSURE_PIN, "wrong dependency snapshot")
    graph = read_graph(CLOSURE.read_bytes())
    require(document["book_sha256"] == graph["book_sha256"], "wrong certified book digest")
    status_data = STATUS.read_bytes()
    checked_status(status_data)
    status = json.loads(status_data)
    sources = document["source_sha256"]
    require(set(sources) == {STATE, GENERATOR} and sources[STATE] == status["source_sha256"]
            and re.fullmatch(r"[0-9a-f]{64}", sources[GENERATOR]), "wrong schema source digest")
    checked_readers = {symbol(tuple_[0])[1]: tuple_ for tuple_ in status["accessor_tuples"]}
    nodes, depths = distances(graph)
    order_data = ORDER.read_bytes()
    checked_order(order_data)
    definitions = functions(json.loads(order_data))
    (key,), default_body = definitions["X86ISA", "X86-ELEM-DEFAULT"]
    (field, value), type_body = definitions["X86ISA", "X86-ELEM-P"]
    defaults, types = field_cases(default_body, key, NIL), field_cases(type_body, field, TRUTH)
    order = {name: (field_type(types[name], value), default) for name, default in defaults.items()}
    meta, fields, bodies = document["interface"], document["fields"], document["selected"]
    require(meta[:6] == [sym("ACL2", "DEFABSSTOBJ"), X86, sym("ACL2", "DEFABSSTOBJ-EVENTS"),
                         sym("ACL2", "DEFSTOBJ"), FOUNDATION, sym("X86ISA", "X86-CORR")],
            "unexpected abstract/foundation events")
    require(props(meta[6]).get("NON-EXECUTABLE") == TRUTH and meta[8] == quote(NIL),
            "unexpected foundation mode or logical constructor")
    rec, create = meta[7]
    for i, (owner, output) in enumerate(zip((X86, NIL, FOUNDATION), (X86, NIL, FOUNDATION))):
        signature(rec[i], 1, [owner], [NIL], owner)
        signature(create[i], 0, NIL, [output], owner)
    xr, xw = meta[9]
    require(signature(xr, 3, [NIL] * 3, [NIL], NIL) == ("X86ISA", "XR")
            and signature(xw, 4, [NIL] * 4, [NIL], NIL) == ("X86ISA", "XW"),
            "unexpected persistent record interface")
    require([symbol(row[1])[1] for row in fields] == list(defaults),
            "field order differs from the checked record dispatch")
    require(len({tuple(row[2][0]) for row in fields}) == len(fields), "duplicate foundation slot name")
    for role in range(3):
        methods = [symbol(entry[role][0]) for row in fields for entry in (row[4], row[5])]
        require(len(methods) == len(set(methods)), "duplicate generated method identity")
    report = [check_field(row, i, nodes, depths, order, checked_readers) for i, row in enumerate(fields)]
    projection = check_projection(fields, bodies)
    return report, projection


def render_source(projection):
    slot, init = projection
    return f"""-- Generated from the checked foundation projection in corpus/acl2/x86-logical-schema.
module

public import Silmaril.Logic.ACL2.Standard.FixedLayout.Schema.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema.Source

open Standard

def appViewPosition : Nat := {slot}
def appViewSlot : FixedLayout.Schema.Slot := .boolean {str(init).lower()}

def appViewRead (state : Object) : Object :=
  (Object.integer appViewPosition).mvNth state

def appViewWrite (value state : Object) : Object :=
  Object.updateNth (Object.integer appViewPosition) value state

def appViewPredicate (value : Object) : Object :=
  if value.equal Object.truth = Object.nil then value.equal Object.nil else Object.truth

end Silmaril.Logic.ACL2.X86Schema.Source
"""


def encode(document):
    lines = [f"  {json.dumps(k)}: {json.dumps(v, separators=(',', ':'))}"
             for k, v in document.items() if k != "fields"]
    lines.append('  "fields": [\n    ' +
                 ",\n    ".join(json.dumps(row, separators=(",", ":")) for row in document["fields"]) + "\n  ]")
    return ("{\n" + ",\n".join(lines) + "\n}\n").encode()


def export(checkout, output):
    (interface, fields, selected), book_sha = read_world(
        checkout, output.with_suffix(".export.log"), "c3-export-logical-schema", "logical-schema.lisp")
    document = {**HEADER, "book_sha256": book_sha, "closure_sha256": CLOSURE_PIN,
                "source_sha256": {name: digest(checkout / "books" / name) for name in (STATE, GENERATOR)},
                "interface": interface, "fields": fields, "selected": selected}
    check(document)
    output.write_bytes(encode(document))


def read_pinned(data):
    require(sha256(data).hexdigest() == PIN, "logical schema differs from the pinned export")
    return check(json.loads(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--emit-lean", type=Path)
    args = parser.parse_args()
    if bool(args.checkout) != bool(args.emit):
        parser.error("--checkout and --emit are required together")
    try:
        if args.checkout:
            export(args.checkout, args.emit)
            return
        report, projection = read_pinned(FIXTURE.read_bytes())
        lean = render_source(projection)
        if args.emit_lean:
            args.emit_lean.write_text(lean, encoding="utf-8")
        else:
            require(SOURCE.read_text(encoding="utf-8") == lean, "Lean projection differs from checked source")
        if args.report:
            prioritized = sorted(report, key=lambda row: min(
                (op["distance"] for op in row["operations"] if op["distance"] is not None), default=sys.maxsize))
            args.report.write_text(json.dumps(prioritized, indent=2) + "\n", encoding="utf-8")
        print(f"Validated {len(report)} logical X86 fields and their generated operation roles")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
