#!/usr/bin/env python3
"""Write the tiny deterministic ELF64 x86-64 fixture used by the checked tests.

The file is built byte by byte with no compiler or linker, so every run writes
the same bytes. It is small enough for kernel checks yet has the features the
region partition must handle: two file-backed PT_LOAD segments, a PT_NOTE that
aliases bytes inside the first load, a PT_GNU_STACK with no file bytes, a
`.plt`, two functions and an alias symbol in `.text`, a NOBITS `.bss`, zero
padding, a nonzero unclaimed gap, symbol tables and the section header table.
The machine code is a handful of fixed instructions; the fixture is not meant
to be run.

Usage: fixture.py [--shift] OUTPUT
"""

import struct
import sys

BASE = 0x400000


def align(n, a):
    return (n + a - 1) // a * a


def build(shift=False):
    """The fixture bytes. `shift` lengthens the note by 16 bytes, which moves every
    later region by 16 file bytes and 16 virtual addresses."""
    ehsize, phent, shent = 64, 56, 64
    phnum = 4
    desc = b"\x01\x00\x00\x00" + (b"\x02\x00\x00\x00" * 4 if shift else b"")
    note = struct.pack("<III", 4, len(desc), 1) + b"SIL\0" + desc
    # PLT-shaped stubs: push/jmp through the GOT, then one lazy-binding entry.
    plt = (bytes.fromhex("ff3502000000" "ff2504000000" "0f1f4000")
           + bytes.fromhex("ff2506000000" "6800000000" "e9e0ffffff"))
    start_code = bytes.fromhex("31ff" "b83c000000" "0f05")  # xor edi,edi; mov eax,60; syscall
    helper_code = bytes.fromhex("8d4701" "c3")  # lea eax,[rdi+1]; ret
    text = start_code + b"\x90" * (16 - len(start_code)) + helper_code
    data = b"silmaril"
    bss_size = 16
    junk = b"\xde\xad\xbe\xef"  # bytes that no header claims: an explicit gap

    note_off = ehsize + phent * phnum
    plt_off = align(note_off + len(note), 16)
    text_off = plt_off + len(plt)
    data_off = align(text_off + len(text), 16)
    junk_off = data_off + len(data)
    symtab_off = align(junk_off + len(junk), 8)

    strtab = b"\0_start\0helper\0entry\0"
    def sname(s):
        return strtab.index(s.encode() + b"\0")
    text_addr = BASE + text_off
    syms = [
        struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0),
        struct.pack("<IBBHQQ", sname("_start"), 0x12, 0, 3, text_addr, len(start_code)),
        struct.pack("<IBBHQQ", sname("helper"), 0x12, 0, 3, text_addr + 16, len(helper_code)),
        struct.pack("<IBBHQQ", sname("entry"), 0x12, 0, 3, text_addr, len(start_code)),
    ]
    symtab = b"".join(syms)
    strtab_off = symtab_off + len(symtab)
    shstrtab = b"\0.note.fixture\0.plt\0.text\0.data\0.bss\0.symtab\0.strtab\0.shstrtab\0"
    shstrtab_off = strtab_off + len(strtab)
    shoff = align(shstrtab_off + len(shstrtab), 8)
    shnum = 9

    def nm(s):
        return shstrtab.index(s.encode() + b"\0")
    data_addr = BASE + 0x1000 + data_off
    sections = [
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
        (nm(".note.fixture"), 7, 2, BASE + note_off, note_off, len(note), 0, 0, 4, 0),
        (nm(".plt"), 1, 6, BASE + plt_off, plt_off, len(plt), 0, 0, 16, 16),
        (nm(".text"), 1, 6, text_addr, text_off, len(text), 0, 0, 16, 0),
        (nm(".data"), 1, 3, data_addr, data_off, len(data), 0, 0, 8, 0),
        (nm(".bss"), 8, 3, data_addr + len(data), junk_off, bss_size, 0, 0, 8, 0),
        (nm(".symtab"), 2, 0, 0, symtab_off, len(symtab), 7, 1, 8, 24),
        (nm(".strtab"), 3, 0, 0, strtab_off, len(strtab), 0, 0, 1, 0),
        (nm(".shstrtab"), 3, 0, 0, shstrtab_off, len(shstrtab), 0, 0, 1, 0),
    ]
    load0_size = text_off + len(text)
    phdrs = [
        (1, 5, 0, BASE, BASE, load0_size, load0_size, 0x1000),
        (1, 6, data_off, data_addr, data_addr, len(data), len(data) + bss_size, 0x1000),
        (4, 4, note_off, BASE + note_off, BASE + note_off, len(note), len(note), 4),
        (0x6474E551, 6, 0, 0, 0, 0, 0, 16),
    ]
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\0" * 9, 2, 62, 1, text_addr, ehsize, shoff, 0,
        ehsize, phent, phnum, shent, shnum, 8)

    out = bytearray(shoff + shent * shnum)
    out[0:ehsize] = ehdr
    for i, ph in enumerate(phdrs):
        struct.pack_into("<IIQQQQQQ", out, ehsize + i * phent, *ph)
    for off, blob in ((note_off, note), (plt_off, plt), (text_off, text), (data_off, data),
                      (junk_off, junk), (symtab_off, symtab), (strtab_off, strtab),
                      (shstrtab_off, shstrtab)):
        out[off:off + len(blob)] = blob
    for i, sh in enumerate(sections):
        struct.pack_into("<IIQQQQIIQQ", out, shoff + i * shent, *sh)
    return bytes(out)


def main():
    args = sys.argv[1:]
    shift = args[:1] == ["--shift"]
    if shift:
        args = args[1:]
    if len(args) != 1:
        raise SystemExit(__doc__)
    with open(args[0], "wb") as f:
        f.write(build(shift))


if __name__ == "__main__":
    main()
