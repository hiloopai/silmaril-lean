#!/usr/bin/env python3
"""Check the pinned operation-mode query, indexed MSR reader, and field projections."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_address_size as address_size
import check_closure_dependencies as closure
import check_logical_schema as schema
import check_object_order as order
from check_status_accessors import (ROOT, TRUTH, call, field_default, functions, object_term,
                                    quote, same, sym)
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-operation-mode/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/OperationMode/Source.lean"
PIN = "217c7fb2af85967b1ec6d61a6a24fc26e5f318a9260389a11a51bac132c227b3"
KEY = sym("KEYWORD", "MSR")
DECLARATIONS = (
    ("X86-OPERATION-MODE", 1, "mode"),
    ("64-BIT-MODEP", 1, "mode64"),
    ("MSRI", 2, "msr"),
    ("MSRI$A", 2, "msrA"),
    ("N12$INLINE", 1, "n12"),
    ("CODE-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->L$INLINE", 1, "descriptorL"),
    ("IA32_EFERBITS->LMA$INLINE", 1, "eferLma"),
    ("IA32_EFERBITS-FIX$INLINE", 1, "eferFix"),
)


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["selector_sha256"], address_size.PIN, "pinned CS reader source")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["constants"], [0, 1, 0, 1], "mode constants and EFER and CS indices")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "operation-mode declaration count")
    for (spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = "X86ISA", spelling
        node = nodes[identity]
        same(schema.signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "operation-mode declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")

    selector = address_size.read_pinned(address_size.FIXTURE.read_bytes())
    same(address_size.generate(selector), address_size.SOURCE.read_text(encoding="utf-8"),
         "generated CS reader source")
    field = next(row for row in json.loads(schema.FIXTURE.read_bytes())["fields"] if row[1] == KEY)
    attrs = schema.props(field[0][1:])
    same((attrs["TYPE"], attrs["INITIALLY"]),
         ([sym("COMMON-LISP", "ARRAY"), [sym("COMMON-LISP", "UNSIGNED-BYTE"), 64], [11]], 0),
         "MSR schema")
    same([sig for sig, _ in rows[2:4]], field[4][:2], "generated MSR signatures")
    definitions = functions(json.loads(order.FIXTURE.read_bytes()))
    same(field_default(definitions, KEY), 0, "MSR record default")
    (field_formal, value), body = definitions["X86ISA", "X86-ELEM-P"]
    cases = order.field_cases(body, field_formal, TRUTH)
    same(cases["MSR"], call("ACL2:UNSIGNED-BYTE-P", quote(64), value), "MSR record predicate")


def generate(document):
    check(document)
    definitions = []
    for (_, _, lean), (sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body)}
""")
    for key, lean, count in (("observations", "observations", 5),
                             ("projection_observations", "projectionObservations", 4),
                             ("read_observations", "readObservations", 3)):
        rows = document[key]
        same(all(len(row) == count for row in rows), True, f"complete {key}")
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        types = " × ".join(["Object"] * count)
        definitions.append(f"def {lean} : List ({types}) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical operation-mode fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "operation-mode fixture digest")
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--emit-lean", type=Path)
    args = parser.parse_args()
    if bool(args.checkout) != bool(args.emit):
        parser.error("--checkout and --emit are required together")
    try:
        if args.checkout:
            (definitions, constants, observations, projection_observations, read_observations), book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-operation-mode", "operation-mode.lisp",
            )
            document = dict(book_sha256=book, closure_sha256=closure.PIN, selector_sha256=address_size.PIN,
                            definitions=definitions, constants=constants, observations=observations,
                            projection_observations=projection_observations, read_observations=read_observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated operation-mode source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
