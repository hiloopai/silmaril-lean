#!/usr/bin/env python3
"""Check the pinned one-byte ModR/M metadata and its logical array lookup."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
from check_logical_schema import signature
from check_status_accessors import NIL, ROOT, TRUTH, object_term, same, sym
from check_step import literal, name, names, term
from check_x86_run import formals, symbol
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-opcode-modrm/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/OpcodeModrm/Source.lean"
PIN = "b65dcc64e1a95a244cead56de0c90a4aef4fb3d4f88efbd634072085d57a5a1c"
DECLARATIONS = (
    ("X86ISA", "ONE-BYTE-OPCODE-MODR/M-P$INLINE", 2, "query"),
    ("X86ISA", "64-BIT-MODE-ONE-BYTE-OPCODE-MODR/M-P$INLINE", 1, "mode64"),
    ("X86ISA", "32-BIT-MODE-ONE-BYTE-OPCODE-MODR/M-P$INLINE", 1, "mode32"),
    ("ACL2", "AREF1", 3, "aref1"),
    ("ACL2", "DEFAULT", 2, "default"),
    ("ACL2", "HEADER", 2, "header"),
    ("ACL2", "ASSOC-EQUAL", 2, "assocEqual"),
    ("ACL2", "ASSOC-KEYWORD", 2, "assocKeyword"),
    ("COMMON-LISP", "EQ", 2, "eq"),
    ("COMMON-LISP", "NULL", 1, "null"),
    ("COMMON-LISP", "NOT", 1, "not"),
    ("COMMON-LISP", "ENDP", 1, "endp"),
    ("COMMON-LISP", "ATOM", 1, "atom"),
)
TABLE_MODES = (64, 32)


def table(row, bits, observations):
    """Validate the exact ordered alist for the compact Lean literal encoding."""
    _, body = row
    quote = sym("COMMON-LISP", "QUOTE")
    array_name = sym("X86ISA", f"{bits}-BIT-MODE-ONE-BYTE-HAS-MODR/M")
    same(body[0], sym("ACL2", "AREF1"), "array call")
    same(body[1], [quote, array_name], "quoted array name")
    def kw(spelling):
        return sym("KEYWORD", spelling)

    header = [kw("HEADER"), kw("DIMENSIONS"), [256], kw("MAXIMUM-LENGTH"), 257,
              kw("DEFAULT"), sym("ACL2", "X"), kw("NAME"), array_name]
    same(body[2][0], quote, "quoted array")
    source = body[2][1]
    same(source[0], header, "array header")
    values = []
    for index, entry in enumerate(source[1:]):
        if entry == [index]:
            values.append(NIL)
        else:
            same(entry, ["pair", index, TRUTH], f"array entry at {index}")
            values.append(TRUTH)
    same(len(values), 256, "array length")
    same(observations, values, f"native sweep in {bits}-bit table")
    return source, header, values


def check(document):
    graph = closure.read_graph(closure.FIXTURE.read_bytes())
    same(document["closure_sha256"], closure.PIN, "pinned step closure")
    same(document["book_sha256"], graph["book_sha256"], "certified machine book digest")
    nodes = {symbol(row["id"]): row for row in graph["declarations"]}
    rows = document["definitions"]
    same(len(rows), len(DECLARATIONS), "ModR/M declaration count")
    for (package, spelling, arity, _), (sig, body) in zip(DECLARATIONS, rows, strict=True):
        identity = package, spelling
        node = nodes[identity]
        same(signature(sig, arity, node["stobjs_in"], node["stobjs_out"], node["stobj_function"]),
             identity, "ModR/M declaration identity")
        encoded = json.dumps([sig[2], body], separators=(",", ":")).encode()
        same(sha256(encoded).hexdigest(), node["body_sha256"], f"translated body for {spelling}")
    return [table(row, bits, sweep) for row, bits, sweep
            in zip(rows[1:3], TABLE_MODES, document["byte_sweeps"], strict=True)]


def generate(document):
    tables = check(document)
    definitions = ["""def byteEntries (index : Nat) : List Bool → Literal
  | [] => .symbol ⟨"COMMON-LISP", "NIL"⟩
  | bit :: tail =>
    .cons (.cons (.integer (Int.ofNat index))
      (.symbol ⟨"COMMON-LISP", if bit then "T" else "NIL"⟩)) (byteEntries (index + 1) tail)
"""]
    for bits, (_, header, values) in zip(TABLE_MODES, tables, strict=True):
        lines = [", ".join("true" if v == TRUTH else "false" for v in values[i:i + 8])
                 for i in range(0, len(values), 8)]
        rendered = ",\n    ".join(lines)
        definitions.append(f"""def table{bits} : Literal :=
  .cons ({literal(header)}) (byteEntries 0 [
    {rendered}])
""")

    def render_literal(value):
        for bits, (source, _, _) in zip(TABLE_MODES, tables, strict=True):
            if value == source:
                return f"table{bits}"
        return literal(value)

    for (_, _, _, lean), (sig, body) in zip(DECLARATIONS, document["definitions"], strict=True):
        definitions.append(f"""def {lean}Name : Name := {name(symbol(sig[0]))}
def {lean}Formals : List Name := {names(formals(sig[2]))}
def {lean} : Raw :=
  {term(body, quote_literal=render_literal)}
""")
    for key, lean in (("observations", "observations"), ("array_observations", "arrayObservations")):
        rows = document[key]
        same(all(len(row) == 3 for row in rows), True, f"complete {key}")
        samples = ",\n".join("  (" + ", ".join(map(object_term, row)) + ")" for row in rows)
        definitions.append(f"def {lean} : List (Object × Object × Object) := [\n{samples}]\n")
    bodies = "\n".join(definitions)
    return f"""-- Generated from the pinned logical one-byte ModR/M fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Source

open Standard Translated

{bodies}
end Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Source
"""


def read_pinned(data):
    same(sha256(data).hexdigest(), PIN, "ModR/M fixture digest")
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
            native, book = read_world(
                args.checkout, args.emit.with_suffix(".export.log"),
                "c3-export-opcode-modrm", "opcode-modrm.lisp",
            )
            definitions, byte_sweeps, observations, array_observations = native
            document = dict(book_sha256=book, closure_sha256=closure.PIN, definitions=definitions,
                            byte_sweeps=byte_sweeps, observations=observations,
                            array_observations=array_observations)
            check(document)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated ModR/M source")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
