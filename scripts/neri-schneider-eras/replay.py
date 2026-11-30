#!/usr/bin/env python3
"""Build the manifest-pinned Article 2 converter and replay it under UBSan."""

import csv
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
MANIFEST = HERE.parents[1] / "docs/projects/fast-gregorian/sources.tsv"
SOURCES = {
    "algorithms/neri_schneider_eras.hpp": "benjoffe/fast-date-benchmarks",
    "algorithms/neri_schneider.hpp": "benjoffe/fast-date-benchmarks",
    "algorithms/benjoffe_article_2.hpp": "benjoffe/fast-date-benchmarks",
    "algorithms/boost.hpp": "benjoffe/fast-date-benchmarks",
    "eaf/date.hpp": "cassioneri/eaf",
    "eaf/common.hpp": "cassioneri/eaf",
}


def main():
    with MANIFEST.open() as manifest:
        rows = {row[1]: row for row in csv.reader(manifest, delimiter="\t") if len(row) == 8}
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for path, repo in SOURCES.items():
            _, name, _, _, rev, _, digest, size = rows[f"{repo}/{path}"]
            url = f"https://raw.githubusercontent.com/{repo}/{rev}/{path}"
            with urlopen(url, timeout=30) as response:
                data = response.read()
            if len(data) != int(size) or hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Source manifest mismatch for {name}")
            target = root / path
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(data)

        exe = root / "replay"
        subprocess.run([
            os.environ.get("CXX", "c++"), "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=undefined", "-fno-sanitize-recover=undefined", "-I", root,
            HERE / "replay.cpp", "-o", exe,
        ], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
