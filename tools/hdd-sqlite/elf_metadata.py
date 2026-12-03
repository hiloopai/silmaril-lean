#!/usr/bin/env python3
"""Emit SQLite HDD candidate ELF header values and compare them with GNU readelf."""

import argparse
import hashlib
import json
import struct
from pathlib import Path


ELF64_HEADER = struct.Struct("<16sHHIQQQIHHHHHH")
FIELDS = (
    "e_type", "e_machine", "e_version", "e_entry", "e_phoff", "e_shoff",
    "e_flags", "e_ehsize", "e_phentsize", "e_phnum", "e_shentsize",
    "e_shnum", "e_shstrndx",
)
READELF_NUMBERS = (
    ("Version", "e_version"),
    ("Entry point address", "e_entry"),
    ("Start of program headers", "e_phoff"),
    ("Start of section headers", "e_shoff"),
    ("Flags", "e_flags"),
    ("Size of this header", "e_ehsize"),
    ("Size of program headers", "e_phentsize"),
    ("Number of program headers", "e_phnum"),
    ("Size of section headers", "e_shentsize"),
    ("Number of section headers", "e_shnum"),
    ("Section header string table index", "e_shstrndx"),
)


def cross_check(ident, header, transcript):
    # readelf prints the identification version before the header's e_version.
    fields = {}
    for line in transcript.splitlines():
        label, sep, value = line.strip().partition(":")
        if sep:
            fields[label] = value.strip()

    def expect(label, expected, convert=str):
        value = fields.get(label)
        if value is None or convert(value) != expected:
            raise ValueError(f"readelf {label}: {value!r} disagrees with {expected!r}")

    expect("Magic", ident, bytes.fromhex)
    expect("Class", "ELF64")
    expect("Data", "2's complement, little endian")
    expect("OS/ABI", "UNIX - System V")
    expect("ABI Version", ident[8], int)
    expect("Type", "DYN", lambda value: value.partition(" ")[0])
    expect("Machine", "Advanced Micro Devices X86-64")
    for label, key in READELF_NUMBERS:
        expect(label, header[key], lambda value: int(value.partition(" ")[0], 0))


def file_span(label, offset, length, file_size):
    end = offset + length
    if end > file_size:
        raise ValueError(f"{label} ends at {end}, past the file size {file_size}")
    return {"start": offset, "end_exclusive": end}


def metadata(blob, transcript):
    if len(blob) < ELF64_HEADER.size:
        raise ValueError("truncated ELF64 header")
    ident, *values = ELF64_HEADER.unpack_from(blob)
    if ident[:9] != b"\x7fELF\x02\x01\x01\x00\x00":
        raise ValueError("expected ELF64 little-endian System V identification")
    header = dict(zip(FIELDS, values, strict=True))
    if (header["e_type"], header["e_machine"], header["e_version"]) != (3, 62, 1):
        raise ValueError("expected an x86-64 ET_DYN ELF with e_version 1")
    if (header["e_ehsize"], header["e_phentsize"], header["e_shentsize"]) != (64, 56, 64):
        raise ValueError("unexpected ELF64 header or table entry size")
    if not (0 < header["e_phnum"] < 0xffff and 0 < header["e_shnum"] < 0xff00
            and header["e_shstrndx"] < header["e_shnum"]):
        raise ValueError("expected ordinary, nonempty ELF header tables")

    bounds = {"elf_header": file_span("ELF header", 0, header["e_ehsize"], len(blob))}
    for name, prefix in (("program", "e_ph"), ("section", "e_sh")):
        length = header[prefix + "entsize"] * header[prefix + "num"]
        bounds[name + "_header_table"] = file_span(
            name + " header table", header[prefix + "off"], length, len(blob),
        )
    cross_check(ident, header, transcript)
    return {
        "schema": "silmaril.hdd.sqlite.elf-candidate.v1",
        "file_size": len(blob),
        "sha256": hashlib.sha256(blob).hexdigest(),
        "sha512": hashlib.sha512(blob).hexdigest(),
        "magic_hex": ident[:4].hex(),
        "e_ident_hex": ident.hex(),
        "elf_header": header,
        "file_bounds": bounds,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("readelf_header", type=Path, help="LC_ALL=C readelf --wide --file-header output")
    args = parser.parse_args()
    try:
        record = metadata(args.elf.read_bytes(), args.readelf_header.read_text(encoding="ascii"))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
