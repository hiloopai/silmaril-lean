"""Record whether #5509's parser can read the exact GCC preprocessing."""

import hashlib
import json
from pathlib import Path
import sys

from clang_parser import parse


def main():
    input_file, output_file = map(Path, sys.argv[1:])
    data = input_file.read_bytes()
    entry = {
        "input_sha256": hashlib.sha256(data).hexdigest(),
        "compiler_options": {"target": "x86_64-linux-gnu", "standard": "gnu17", "parserArguments": []},
    }
    try:
        parsed = parse(data, {"source": "sqlite3.c", "compiler": entry["compiler_options"]})
    except ValueError as error:
        if not str(error).startswith("libclang rejected the preprocessed TU:"):
            raise
        entry.update(status="rejected", diagnostic=str(error))
    else:
        entry.update(status="parsed", definitions=sum(row.definition for row in parsed.functions.values()))
    output_file.write_text(json.dumps(entry, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
