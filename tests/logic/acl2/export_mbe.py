#!/usr/bin/env python3
"""Export ACL2 8.7's mbe bodies, guards and guard obligations for tiny synthetic definitions."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from export_bit_selection import export


BOOK = "std/util/bstar"
INPUTS = (f"books/{BOOK}.lisp", "axioms.lisp")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        export(args.checkout, args.output, book=BOOK, inputs=INPUTS,
               samples="mbe-samples.lsp", metadata="mbe-world.lsp", driver="export-mbe")
    except ValueError as error:
        parser.exit(1, f"{error}\n")
