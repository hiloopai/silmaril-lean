#!/usr/bin/env python3
"""Reproduce complete logical peripheral observations and their Lean fixture."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_peripheral_clock as clock
import check_peripheral_counter as counter
import check_peripheral_tty as tty
import check_peripheral_write as physical
from check_status_accessors import ROOT, object_term, same
from export_dependencies import read_world

FIXTURE = ROOT / "corpus/acl2/x86-peripherals-total/acl2-8.7.json"
SOURCE = ROOT / "Silmaril/Logic/ACL2/X86Run/Status/Peripherals/Observations.lean"
PIN = "2cf1a11fe2c16082853f663b8d9ac84780c8d2336b154f0f126622f9d60dca2b"


def digest(data):
    return sha256(data).hexdigest()


def pinned_sources():
    counter_fixture = counter.read_pinned(counter.FIXTURE.read_bytes())
    clock_data = clock.FIXTURE.read_bytes()
    tty_data = tty.FIXTURE.read_bytes()
    same(clock.generate(clock.read_pinned(clock_data)), clock.SOURCE.read_text(encoding="utf-8"),
         "clock translation generated in Lean")
    tty_fixture = json.loads(tty_data)
    same(tty.generate(tty_fixture), tty.SOURCE.read_text(encoding="utf-8"),
         "TTY translations generated in Lean")
    physical_data = physical.FIXTURE.read_bytes()
    same(physical.generate(physical.read_pinned(physical_data)), physical.SOURCE.read_text(encoding="utf-8"),
         "complete translated body generated in Lean")
    pins = dict(book_sha256=counter_fixture["book_sha256"],
                physical_sha256=digest(physical_data), clock_sha256=digest(clock_data),
                tty_sha256=digest(tty_data))
    return pins, counter_fixture["definitions"][0], tty_fixture["definitions"][:2]


def checked_export(native, book):
    pins, peripheral, buffers = pinned_sources()
    same(book, pins["book_sha256"], "certified machine book digest")
    signature, body, tty_rows, observations = native
    same([signature, body], peripheral, "native complete peripheral body")
    same(tty_rows, buffers, "native TTY bodies and signatures")
    return dict(**pins, observations=observations)


def generate(document):
    pins, _, _ = pinned_sources()
    same({key: document[key] for key in pins}, pins, "peripheral composition sources")
    rows = document["observations"]
    same(bool(rows) and all(len(row) == 2 for row in rows), True, "complete peripheral observations")
    observations = ",\n".join(f"  ({object_term(state)}, {object_term(result)})" for state, result in rows)
    return f"""-- Generated from the pinned complete logical peripheral observations.
module

public import Silmaril.Logic.ACL2.Standard.Objects.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Peripherals

open Standard

def observations : List (Object × Object) := [
{observations}]

end Silmaril.Logic.ACL2.X86Run.Status.Peripherals
"""


def read_pinned(data):
    same(digest(data), PIN, "peripheral observation fixture digest")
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
            native, book = read_world(args.checkout, args.emit.with_suffix(".export.log"),
                                      "c3-export-peripherals-total", "peripherals-total.lisp")
            document = checked_export(native, book)
            entries = [f"  {json.dumps(key)}: {json.dumps(value, separators=(',', ':'))}"
                       for key, value in document.items()]
            args.emit.write_text("{\n" + ",\n".join(entries) + "\n}\n", encoding="utf-8")
        else:
            generated = generate(read_pinned(FIXTURE.read_bytes()))
            if args.emit_lean:
                args.emit_lean.write_text(generated, encoding="utf-8")
            else:
                same(generated, SOURCE.read_text(encoding="utf-8"), "generated peripheral observations")
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
