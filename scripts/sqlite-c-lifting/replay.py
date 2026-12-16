"""Measure the selected SQLite symbols and optionally reproduce the two GCC artifacts."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c"
TU = ROOT / "corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/build-queries/translation-unit.i"
ELF = ROOT / "corpus/elf/sqlite/x86_64/libsqlite3.so"
PINS = {
    SOURCE: "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52",
    TU: "31992f073781a1cdbd06ee2a00b2de14b62d87b5e81199dbb6a0fb7dfb7b6f1d",
    ELF: "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8",
}
# Source definition line, ELF virtual address, symbol size in bytes.
SELECTED = {
    "sqlite3_libversion_number": (188462, 0x13820, 6),
    "sqlite3_threadsafe": (188468, 0x13830, 6),
    "sqlite3_keyword_count": (187121, 0x13800, 6),
    "sqlite3_global_recover": (192343, 0xe2cd0, 3),
    "noopMutexInit": (30794, 0xff90, 3),
    "noopMutexEnd": (30795, 0x1ad30, 3),
    "pthreadMutexInit": (31083, 0x1ad40, 3),
    "pthreadMutexEnd": (31084, 0x1ad50, 3),
    "sqlite3_str_length": (34112, 0x10060, 11),
    "memjrnlFileSize": (110099, 0x120b0, 10),
    "pthreadMutexEnter": (31244, 0x15590, 5),
}


def run(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True, env={**os.environ, "LC_ALL": "C"})


def verify(path, expected):
    digest = sha256(path.read_bytes()).hexdigest()
    if digest != expected:
        raise ValueError(f"unexpected {path.name} hash {digest}")
    print(f"{path.name}  {digest}")


def measure():
    tables = {}
    for row in run("readelf", "-Ws", ELF).splitlines():
        if row.startswith("Symbol table "):
            entries = tables[row.split("'")[1]] = []
        cols = row.split()
        if len(cols) >= 8 and cols[3] == "FUNC" and cols[6] != "UND" and int(cols[2]) > 0:
            entries.append((cols[7], int(cols[1], 16), int(cols[2])))

    source = SOURCE.read_bytes().split(b"\n")
    for name, (line, address, size) in SELECTED.items():
        if name.encode() + b"(" not in source[line - 1] or b"{" not in source[line - 1]:
            raise ValueError(f"expected definition of {name} at line {line}")
        if [s for s in tables[".symtab"] if s[0] == name] != [(name, address, size)]:
            raise ValueError(f"unexpected symbol extent for {name}")
        print(f"{name:26} sqlite3.c:{line:<6}  0x{address:05x}  {size:2} bytes")

    for table, expected in [(".symtab", (11, 1620)), (".dynsym", (5, 276))]:
        entries = tables[table]
        selected = sum(name in SELECTED for name, _, _ in entries)
        if (selected, len(entries)) != expected:
            raise ValueError(f"unexpected {table} counts")
        print(f"{table} selected {selected} of {len(entries)} defined nonempty FUNC entries")


def rebuild():
    receipt = json.loads((ELF.parent / "receipt.json").read_text())
    for tool, field in [("gcc", "compiler"), ("ld", "binutils")]:
        version = run(tool, "--version").splitlines()[0]
        if version != receipt[field]:
            raise ValueError(f"expected {receipt[field]}, found {version}")
        print(version)
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        flags = ["-O2", "-g0", "-ffile-prefix-map=/build/sqlite=.", "-DSQLITE_THREADSAFE=1", "-MMD"]
        if flags != receipt["cflags"].split():
            raise ValueError("unexpected compiler flags")
        for mode, filename in [("-E", TU.name), ("-c", "sqlite3.o")]:
            run("gcc", *flags, "-MF", out / "dependencies.d", "-fPIC", mode, SOURCE.name,
                "-o", out / filename, cwd=SOURCE.parent)
        run("gcc", "-shared", "-Wl,-soname,libsqlite3.so.0", "-o", ELF.name, "sqlite3.o", "-lm", cwd=out)
        for path in (TU, ELF):
            verify(out / path.name, PINS[path])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true")
    args = parser.parse_args()
    for artifact, pin in PINS.items():
        verify(artifact, pin)
    measure()
    if args.rebuild:
        rebuild()
