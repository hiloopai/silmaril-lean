#!/usr/bin/env python3
"""Check the pinned logical TTY buffer operations and generate their Lean source."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_logical_schema as schema
import check_object_order as order
from check_status_accessors import NIL, ROOT, TRUTH, call, field_default, functions, object_term, quote, same
from check_step import name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-peripheral-tty/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/PeripheralTTY/Source.lean"
DECLARATIONS = (
    ("READ-TTY", "read"),
    ("WRITE-TTY", "write"),
    ("TTY-BUFFER-FIX", "bufferFix"),
    ("TTY-IN", "input"),
    ("TTY-IN$A", "inputA"),
    ("!TTY-IN", "setInput"),
    ("!TTY-IN$A", "setInputA"),
    ("TTY-OUT", "output"),
    ("TTY-OUT$A", "outputA"),
    ("!TTY-OUT", "setOutput"),
    ("!TTY-OUT$A", "setOutputA"),
)
OBSERVATIONS = (("fixObservations", 2), ("readObservations", 2), ("writeObservations", 3))


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    same(document["closure_sha256"], closure.PIN, "pinned translated closure")
    same(document["schema_sha256"], schema.PIN, "pinned logical schema")

    nodes = {symbol(node["id"]): node for node in graph["declarations"]}
    definitions = document["definitions"]
    for (spelling, _), (sig, body) in zip(DECLARATIONS, definitions, strict=True):
        identity = ("X86ISA", spelling)
        node = nodes[identity]
        same(schema.signature(sig, node["arity"], node["stobjs_in"], node["stobjs_out"],
                              node["stobj_function"]), identity, f"{spelling} signature")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"{spelling} translated body")

    fields = {symbol(row[1])[1]: row for row in json.loads(schema.FIXTURE.read_bytes())["fields"]}
    rules = functions(json.loads(order.FIXTURE.read_bytes()))
    (field_formal, value), body = rules["X86ISA", "X86-ELEM-P"]
    predicates = order.field_cases(body, field_formal, TRUTH)
    fixes = []
    for i, (key, (sig, test, fix)) in enumerate(
            zip(("TTY-IN", "TTY-OUT"), document["fix_cases"], strict=True)):
        field = fields[key]
        same(schema.props(field[0][1:])["INITIALLY"], NIL, f"{key} schema default")
        same(field_default(rules, field[1]), NIL, f"{key} record default")
        same(predicates[key], call("X86ISA:TTY-BUFFERP", value), f"{key} record predicate")
        for offset, schema_index in ((0, 4), (2, 5)):
            start = 3 + 4 * i + offset
            same([row[0] for row in definitions[start:start + 2]], field[schema_index][:2],
                 f"{key} public and abstract signatures")
        same(schema.signature(sig, 2, [NIL, NIL], [NIL], NIL),
             ("X86ISA", "X86-ELEM-FIX"), "TTY fix dispatcher")
        field_formal, fix_value = sig[2]
        same(test, call("EQL", field_formal, quote(field[1])), f"{key} fix key")
        same(fix, call("X86ISA:TTY-BUFFER-FIX", fix_value), f"{key} selected fix")
        fixes.append(([fix_value], fix))

    for key, arity in OBSERVATIONS:
        rows = document[key]
        same(bool(rows) and all(len(row) == arity for row in rows), True, f"complete {key}")
    return fixes


def generate(document):
    fixes = check(document)
    declarations = []

    def body(lean, scope, raw):
        return f"def {lean}Formals : List Name := {names(formals(scope))}\ndef {lean} : Raw :=\n  {term(raw)}\n"

    for (_, lean), (sig, raw) in zip(DECLARATIONS, document["definitions"], strict=True):
        declarations.append(f"def {lean}Name : Name := {name(symbol(sig[0]))}\n" + body(lean, sig[2], raw))
    for lean, (scope, raw) in zip(("inputFix", "outputFix"), fixes, strict=True):
        declarations.append(body(lean, scope, raw))
    for lean, arity in OBSERVATIONS:
        rows = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in document[lean])
        types = " × ".join(["Object"] * arity)
        declarations.append(f"def {lean} : List ({types}) := [\n{rows}]\n")
    bodies = "\n".join(declarations)
    return f"""-- Generated from the pinned logical TTY fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Source
"""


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
            native, book = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                      "c3-export-peripheral-tty", "peripheral-tty.lisp")
            document = dict(book_sha256=book, closure_sha256=closure.PIN, schema_sha256=schema.PIN)
            keys = ("definitions", "fix_cases", *(key for key, _ in OBSERVATIONS))
            document.update(zip(keys, native, strict=True))
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(json.loads(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated TTY source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
