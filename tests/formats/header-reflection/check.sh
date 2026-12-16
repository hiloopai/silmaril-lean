#!/usr/bin/env bash
set -euo pipefail
lib=$(realpath "${1:?Supply an x86-64 Linux libsqlite3.so}")
cd "$(dirname "$0")/../../.."
src=tests/formats/header-reflection
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake build --wfail +Silmaril.Elf.CAbi.{Header,EntryHeader}.Reflect.Checks \
  +Silmaril.Formats.Sqlite.{File,Wal}.Header.Reflect.Checks
lake env lean -DwarningAsError=true "$src/Axioms.lean"

gcc -m32 -c -x c /dev/null -o "$tmp/rel.o"
python3 - "$tmp" "$lib" <<'PY'
import sqlite3
import struct
import sys
from pathlib import Path

tmp = Path(sys.argv[1])
with sqlite3.connect(tmp / "db") as db:
    db.executescript("PRAGMA page_size=65536; CREATE TABLE t(x); PRAGMA user_version=16909060;")
    db.execute("PRAGMA journal_mode=WAL")
    db.execute("INSERT INTO t VALUES (1)")
    db.commit()
    with open(tmp / "db-wal", "rb") as wal:
        (tmp / "wal").write_bytes(wal.read(32))

# Extract a single entry of each kind without reading either table in full.
with open(sys.argv[2], "rb") as f:
    header = f.read(64)
    if header[:6] != b"\x7fELF\x02\x01":
        raise ValueError("expected little-endian ELF64")
    ph, sh = struct.unpack_from("<QQ", header, 32)
    psize, pcount, ssize, scount = struct.unpack_from("<4H", header, 54)
    if not (ph and sh and psize == 56 and ssize == 64 and pcount > 0 and scount > 1):
        raise ValueError("expected standard tables with a non-null section")
    f.seek(ph)
    (tmp / "ph").write_bytes(f.read(psize))
    f.seek(sh + ssize)
    (tmp / "sh").write_bytes(f.read(ssize))
PY

lake env lean -DwarningAsError=true --run "$src/Probe.lean" "$lib" "$tmp" > "$tmp/headers.c"
for cc in gcc clang; do
  "$cc" -std=c11 -Wall -Werror -fsyntax-only "$tmp/headers.c"
done
echo "Verified ELF and SQLite database/WAL header probes and all four ELF layouts."
