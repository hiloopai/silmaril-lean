#!/usr/bin/env python3
"""Replay the pinned native source against its elapsed-time contracts."""

import csv
import hashlib
import html
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
MANIFEST = HERE.parents[1] / "docs/projects/fast-gregorian/sources.tsv"
WORLD = "benjoffe/fast-world-calendars/"
WORLD_FILES = (
    "time/_common.hpp",
    "time/algorithms/benjoffe.hpp",
    "time/algorithms/consroe.hpp",
    "time/algorithms/neri.hpp",
    "time/algorithms/traditional.hpp",
    "util/_portable_uint128.hpp",
)


def fetch(row):
    _, name, _, url, _, _, digest, size = row
    url = url.replace("https://github.com/", "https://raw.githubusercontent.com/").replace("/blob/", "/")
    with urlopen(url, timeout=30) as response:
        data = response.read()
    if len(data) != int(size) or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Source manifest mismatch for {name}")
    return data


def original_functions(rows):
    neri = fetch(rows["cassioneri/calendar/benchmarks/to_time.cpp"]).decode()
    neri = neri[neri.index("namespace neri_schneider {"):neri.index("namespace ubiquitous {")]

    consroe = fetch(rows["muldiv.html"]).decode()
    blocks = re.findall(r"<code[^>]*>(.*?)</code>", consroe, re.DOTALL)
    code = next(html.unescape(re.sub(r"<[^>]*>", "", block))
                for block in blocks if "0x0012345700111112" in block and "time_bogo_2" in block)
    code = code[code.index("// Accurate to 1198378"):]
    return "using time2_t = TIME_S;\n" + neri + code


def main():
    with MANIFEST.open() as manifest:
        rows = {row[1]: row for row in csv.reader(manifest, delimiter="\t") if len(row) == 8}
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for path in WORLD_FILES:
            destination = root / path
            destination.parent.mkdir(exist_ok=True, parents=True)
            destination.write_bytes(fetch(rows[WORLD + path]))
        (root / "originals.hpp").write_text(original_functions(rows))
        exe = root / "replay"
        subprocess.run([
            os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=undefined", "-fno-sanitize-recover=undefined", "-I", root,
            HERE / "replay.cpp", "-o", exe,
        ], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
