"""Regenerate the DASL canary from the pinned SQLite ELF and compare its wire bytes."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "corpus/variants/sqlite/3.54.1/default/x86_64/Og/unstripped/libsqlite3.so"
FIXTURE = ROOT / "Silmaril/Elf/Corpus/SqliteTranslationRecord/WireFixture.lean"
SHA256 = "2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6"


def readelf(option):
    return subprocess.check_output(["readelf", option, str(ARTIFACT)], text=True)


def body(artifact, symbol, index, binding, address, size, file_offset):
    _, separator, symbols = readelf("-Ws").partition("Symbol table '.symtab'")
    want = rf"^\s*{index}:\s+0*{address:x}\s+{size}\s+FUNC\s+{binding}\s+DEFAULT\s+\d+\s+{symbol}$"
    if not separator or not re.search(want, symbols, re.M):
        raise ValueError(f"static symbol extent differs for {symbol}")
    loads = []
    for line in readelf("-Wl").splitlines():
        fields = line.split()
        if fields and fields[0] == "LOAD":
            offset, va, _, filesz, memsz = (int(x, 16) for x in fields[1:6])
            if va < address + size and address < va + memsz:
                loads.append((offset, va, filesz, fields[6:-1]))
    if len(loads) != 1:
        raise ValueError(f"ambiguous PT_LOAD for {symbol}")
    offset, va, filesz, flags = loads[0]
    if flags != ["R", "E"] or not va <= address < address + size <= va + filesz:
        raise ValueError(f"{symbol} is outside a file-backed RX extent")
    if offset + address - va != file_offset:
        raise ValueError(f"file offset differs for {symbol}")
    return artifact[file_offset:file_offset + size]


def head(major, value):
    if value < 24:
        return bytes([(major << 5) | value])
    width = next(width for width in (1, 2, 4, 8) if value < 1 << (8 * width))
    tag = {1: 24, 2: 25, 4: 26, 8: 27}[width]
    return bytes([(major << 5) | tag]) + value.to_bytes(width, "big")


def encode(value):
    """Canonical CBOR subset used by this fixture (unsigned integers, bytes, text, arrays)."""
    if isinstance(value, int):
        return head(0, value)
    if isinstance(value, str):
        raw = value.encode("utf-8")
        return head(3, len(raw)) + raw
    if isinstance(value, bytes):
        return head(2, len(value)) + value
    if isinstance(value, list):
        return head(4, len(value)) + b"".join(map(encode, value))
    raise TypeError(type(value))


def regenerate():
    artifact = ARTIFACT.read_bytes()
    if sha256(artifact).hexdigest() != SHA256:
        raise ValueError("SQLite -Og artifact digest differs")
    if not re.search(r"^\s*\[26\]\s+\.symtab\s+SYMTAB\s", readelf("-SW"), re.M):
        raise ValueError("expected static symbol table at ELF section 26")
    pure = body(artifact, "sqlite3_threadsafe", 2854, "GLOBAL", 0x1CB2E, 6, 0x1CB2E)
    buffer = body(artifact, "sqlite3Get4byte", 1294, "LOCAL", 0x29C41, 5, 0x29C41)
    return encode([
        "silmaril/translation-record/v1",
        [SHA256, "x86-ext-sequential-first-return/v1", "sqlite-3541-og-threadsafe-get4/v1"],
        [
            [["sqlite3_threadsafe", "pure", [26, 2854, 0x1CB2E, 0x1CB2E, 6],
              ["x86-64", "pure-accumulator/v1", "()->i32", "sysv64", "no-imports/v1", "eax-flags-ret-slot/v1"],
              pure, "sqlite/threadsafe-return-one/v1"], ["pure-accumulator"], ["return-slot"], ["candidate"]],
            [["sqlite3Get4byte", "buffer", [26, 1294, 0x29C41, 0x29C41, 5],
              ["x86-64", "buffer-recipe/v1", "ptr->u32", "sysv64", "no-imports/v1", "read4-ret-slot/v1"],
              buffer, "be-get4/v1"], ["buffer-get4"], ["return-slot", "readable-buffer"], ["candidate"]],
        ],
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="also write the checked wire bytes")
    args = parser.parse_args()
    wire = regenerate()
    literal = re.search(r"def exportWire : ByteArray := ⟨#\[([^\]]+)\]⟩", FIXTURE.read_text(encoding="utf-8"))
    if literal is None or wire != bytes(int(value, 16) for value in literal[1].split(",")):
        raise ValueError("regenerated DASL differs from the Lean wire fixture")
    if args.out is not None:
        args.out.write_bytes(wire)
    print(f"Both ELF spans and the {len(wire)} canonical DASL bytes match ({sha256(wire).hexdigest()}).")


if __name__ == "__main__":
    main()
