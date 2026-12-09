"""Read the ELF64 little-endian tables that the region partition needs.

The reader is deliberately small. It reads the file header, program headers,
section headers, section names and the symbol tables. It decodes no
instructions and trusts no field it has not bounds-checked against the file.
"""

import struct
from dataclasses import dataclass, field

EHDR = struct.Struct("<16sHHIQQQIHHHHHH")
PHDR = struct.Struct("<IIQQQQQQ")
SHDR = struct.Struct("<IIQQQQIIQQ")
SYM = struct.Struct("<IBBHQQ")

PT_NAMES = {
    0: "PT_NULL", 1: "PT_LOAD", 2: "PT_DYNAMIC", 3: "PT_INTERP", 4: "PT_NOTE",
    6: "PT_PHDR", 7: "PT_TLS", 0x6474E550: "PT_GNU_EH_FRAME",
    0x6474E551: "PT_GNU_STACK", 0x6474E552: "PT_GNU_RELRO",
    0x6474E553: "PT_GNU_PROPERTY",
}
SHT_NOBITS = 8
SHT_SYMTAB = 2
SHT_DYNSYM = 11
SHF_ALLOC = 0x2
SHF_EXECINSTR = 0x4
STT_FUNC = 2


class ElfError(ValueError):
    pass


@dataclass
class Segment:
    index: int
    p_type: int
    flags: int
    offset: int
    vaddr: int
    filesz: int
    memsz: int
    align: int

    @property
    def type_name(self):
        return PT_NAMES.get(self.p_type, f"PT_{self.p_type:#x}")


@dataclass
class Section:
    index: int
    name: str
    sh_type: int
    flags: int
    addr: int
    offset: int
    size: int
    link: int
    entsize: int

    @property
    def nobits(self):
        return self.sh_type == SHT_NOBITS

    @property
    def file_length(self):
        """Bytes this section occupies in the file (zero for NOBITS)."""
        return 0 if self.nobits else self.size


@dataclass
class Symbol:
    table: str
    index: int
    name: str
    value: int
    size: int
    kind: int
    shndx: int


@dataclass
class Elf:
    blob: bytes
    header: dict
    segments: list = field(default_factory=list)
    sections: list = field(default_factory=list)

    def symbols(self):
        out = []
        for sec in self.sections:
            if sec.sh_type not in (SHT_SYMTAB, SHT_DYNSYM) or sec.entsize != SYM.size:
                continue
            if not 0 < sec.link < len(self.sections):
                continue
            strtab = self.sections[sec.link]
            names = self.blob[strtab.offset:strtab.offset + strtab.file_length]
            for i in range(sec.size // SYM.size):
                st_name, info, _other, shndx, value, size = SYM.unpack_from(
                    self.blob, sec.offset + i * SYM.size)
                end = names.find(b"\0", st_name)
                name = names[st_name:end].decode("utf-8", "replace") if st_name else ""
                out.append(Symbol(sec.name, i, name, value, size, info & 0xF, shndx))
        return out

    def vaddr_to_offset(self, vaddr, length):
        """File offset of `[vaddr, vaddr + length)` if one PT_LOAD maps it from the file."""
        for seg in self.segments:
            if seg.p_type != 1:
                continue
            if seg.vaddr <= vaddr and vaddr + length <= seg.vaddr + seg.filesz:
                return seg.offset + (vaddr - seg.vaddr)
        return None


def _span_ok(offset, length, size):
    return 0 <= offset and offset + length <= size


def parse(blob):
    if len(blob) < EHDR.size:
        raise ElfError("truncated ELF64 header")
    ident, *values = EHDR.unpack_from(blob)
    if ident[:4] != b"\x7fELF" or ident[4] != 2 or ident[5] != 1:
        raise ElfError("expected an ELF64 little-endian file")
    names = ("e_type", "e_machine", "e_version", "e_entry", "e_phoff", "e_shoff",
             "e_flags", "e_ehsize", "e_phentsize", "e_phnum", "e_shentsize",
             "e_shnum", "e_shstrndx")
    header = dict(zip(names, values, strict=True))
    if header["e_ehsize"] != EHDR.size:
        raise ElfError("unexpected e_ehsize")
    elf = Elf(blob, header)
    if header["e_phnum"]:
        if header["e_phentsize"] != PHDR.size:
            raise ElfError("unexpected e_phentsize")
        if not _span_ok(header["e_phoff"], PHDR.size * header["e_phnum"], len(blob)):
            raise ElfError("program header table outside the file")
        for i in range(header["e_phnum"]):
            p_type, flags, off, vaddr, _paddr, filesz, memsz, align = PHDR.unpack_from(
                blob, header["e_phoff"] + i * PHDR.size)
            if filesz and not _span_ok(off, filesz, len(blob)):
                raise ElfError(f"segment {i} outside the file")
            elf.segments.append(Segment(i, p_type, flags, off, vaddr, filesz, memsz, align))
    if header["e_shnum"]:
        if header["e_shentsize"] != SHDR.size:
            raise ElfError("unexpected e_shentsize")
        if not _span_ok(header["e_shoff"], SHDR.size * header["e_shnum"], len(blob)):
            raise ElfError("section header table outside the file")
        raw = []
        for i in range(header["e_shnum"]):
            raw.append(SHDR.unpack_from(blob, header["e_shoff"] + i * SHDR.size))
        if not header["e_shstrndx"] < len(raw):
            raise ElfError("bad e_shstrndx")
        str_off, str_size = raw[header["e_shstrndx"]][4], raw[header["e_shstrndx"]][5]
        if not _span_ok(str_off, str_size, len(blob)):
            raise ElfError("section name table outside the file")
        strtab = blob[str_off:str_off + str_size]
        for i, (name, sh_type, flags, addr, off, size, link, _info, _align, entsize) in enumerate(raw):
            end = strtab.find(b"\0", name)
            sec = Section(i, strtab[name:end].decode("utf-8", "replace"), sh_type, flags,
                          addr, off, size, link, entsize)
            if sec.file_length and not _span_ok(off, size, len(blob)):
                raise ElfError(f"section {i} outside the file")
            elf.sections.append(sec)
    return elf
