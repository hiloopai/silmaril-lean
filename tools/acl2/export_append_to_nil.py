#!/usr/bin/env python3
"""Check the stock ACL2 8.7 APPEND-TO-NIL theorem and induction metadata."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from export_recursive import COMMIT, TOOLS, lisp_string, pinned_image


def export(checkout):
    acl2 = pinned_image(checkout)
    with tempfile.TemporaryDirectory(prefix="acl2-append-to-nil-") as directory:
        path = Path(directory) / "append-to-nil.sexp"
        commands = (
            ":q\n(handler-case (progn\n"
            f"  (load {lisp_string(TOOLS / 'recursive-source.lisp')})\n"
            f"  (silmaril-export-append-to-nil {lisp_string(path)} {lisp_string(COMMIT)})\n"
            "  (sb-ext:exit :code 0))\n"
            "  (error (c) (format *error-output* \"~a~%\" c) (sb-ext:exit :code 1)))\n"
        )
        result = subprocess.run(
            [acl2], input=commands, text=True, cwd=checkout,
            env={**os.environ, "ACL2_CUSTOMIZATION": "NONE", "LC_ALL": "C"},
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode or not path.is_file():
            raise SystemExit(result.stdout)
        return path.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--output", type=Path, help="write the export here instead of checking the fixture")
    args = parser.parse_args()
    data = export(args.checkout.resolve())
    fixture = TOOLS.parents[1] / "corpus/acl2/append-to-nil/acl2-8.7.sexp"
    if args.output:
        args.output.write_bytes(data)
    elif data != fixture.read_bytes():
        raise SystemExit("Stock ACL2 export differs from the committed APPEND-TO-NIL fixture")
    print(f"APPEND-TO-NIL export SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
