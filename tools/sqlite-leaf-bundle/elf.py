"""File inventory for pinned little-endian AMD64 ELF inputs."""

from dataclasses import dataclass
from hashlib import sha256
from struct import Struct

ELF_HEADER = Struct("<16sHHIQQQIHHHHHH")
SECTION = Struct("<IIQQQQIIQQ")
SEGMENT = Struct("<IIQQQQQQ")
SYMBOL = Struct("<IBBHQQ")
DYNAMIC = Struct("<qQ")
REL = Struct("<QQ")
RELA = Struct("<QQq")
FILE_KINDS = {1: "relocatable", 2: "executable", 3: "shared"}


@dataclass(frozen=True)
class Section:
    kind: int
    flags: int
    address: int
    offset: int
    size: int
    link: int
    info: int
    entry_size: int


@dataclass(frozen=True)
class Segment:
    kind: int
    flags: int
    offset: int
    address: int
    file_size: int
    memory_size: int

    def contains_file_span(self, address, size):
        return self.address <= address and address + size <= self.address + self.file_size


class Elf:
    def __init__(self, data, artifact):
        self.data = data
        self.artifact = artifact
        if sha256(data).hexdigest() != artifact["sha256"]:
            raise ValueError(f"{artifact['id']}: artifact digest mismatch")
        ident, kind, machine, version, _, phoff, shoff, _, ehsize, phsize, phnum, shsize, shnum, _ = (
            ELF_HEADER.unpack(self.span(0, ELF_HEADER.size))
        )
        if (ident[:7] != b"\x7fELF\x02\x01\x01" or machine != 62 or version != 1
                or ehsize != ELF_HEADER.size or FILE_KINDS.get(kind) != artifact["kind"]):
            raise ValueError("expected the pinned ELF64 little-endian AMD64 file kind")
        if not shnum or shsize != SECTION.size or phnum == 0xffff:
            raise ValueError("unsupported ELF section or segment numbering")
        if phnum and phsize != SEGMENT.size:
            raise ValueError("unsupported ELF segment size")
        if kind == 1 and phnum:
            raise ValueError("ET_REL unexpectedly has program headers")
        self.sections = [
            Section(ty, flags, va, off, size, link, info, entry_size)
            for _, ty, flags, va, off, size, link, info, _, entry_size
            in SECTION.iter_unpack(self.span(shoff, shsize * shnum))
        ]
        self.segments = [
            Segment(ty, flags, off, va, filesz, memsz)
            for ty, flags, off, va, _, filesz, memsz, _
            in SEGMENT.iter_unpack(self.span(phoff, phsize * phnum))
        ]
        self.loads = [segment for segment in self.segments if segment.kind == 1]
        for segment in self.loads:
            self.span(segment.offset, segment.file_size)
            if segment.file_size > segment.memory_size:
                raise ValueError("invalid PT_LOAD size")
        self.relocated_sections = self.rel_sections() if kind == 1 else set()
        self.text_relocated = self.linked_text_relocated() if kind != 1 else False

    def span(self, offset, size):
        if not 0 <= offset <= offset + size <= len(self.data):
            raise ValueError("ELF range outside file")
        return self.data[offset:offset + size]

    def linked_offset(self, address, size):
        mappings = [s for s in self.loads if s.contains_file_span(address, size)]
        if len(mappings) != 1:
            raise ValueError("expected one file-backed PT_LOAD mapping")
        return mappings[0], mappings[0].offset + address - mappings[0].address

    def rel_sections(self):
        targets = set()
        for section in self.sections:
            if section.kind in (19, 0x60000001, 0x60000002, 0x6fffff00):
                raise ValueError("unsupported packed ET_REL relocation section")
            if section.kind not in (4, 9):
                continue
            entry_size = RELA.size if section.kind == 4 else REL.size
            if (section.entry_size != entry_size or section.size % entry_size
                    or not 0 < section.info < len(self.sections)):
                raise ValueError("invalid ET_REL relocation section")
            self.span(section.offset, section.size)
            if section.size:
                targets.add(section.info)
        return targets

    def linked_text_relocated(self):
        dynamic = [s for s in self.segments if s.kind == 2]
        if not dynamic:
            return False
        if len(dynamic) != 1:
            raise ValueError("ambiguous PT_DYNAMIC")
        table = dynamic[0]
        tags = {}
        for tag, value in DYNAMIC.iter_unpack(self.span(table.offset, table.file_size)):
            if tag == 0:
                break
            tags.setdefault(tag, []).append(value)
        else:
            raise ValueError("missing DT_NULL")

        def tag(number):
            values = tags.get(number, [])
            if len(values) > 1:
                raise ValueError("duplicate ELF dynamic relocation tag")
            return values[0] if values else None

        # DT_TEXTREL, DF_TEXTREL, DT_RELR and Android packed relocation tables.
        if 22 in tags or (tag(30) or 0) & 4 or tags.keys() & {
                35, 36, 37, 0x6000000f, 0x60000010, 0x60000011, 0x60000012,
                0x6fffe000, 0x6fffe001, 0x6fffe003}:
            return True

        def offsets(address, size, encoding):
            if not size:
                return []
            if size % encoding.size:
                raise ValueError("mis-sized dynamic relocation table")
            _, offset = self.linked_offset(address, size)
            return [row[0] for row in encoding.iter_unpack(self.span(offset, size))]

        targets = []
        for addr, size, width, encoding in ((7, 8, 9, RELA), (17, 18, 19, REL)):
            if tag(addr) is not None:
                if tag(width) != encoding.size or tag(size) is None:
                    raise ValueError("unsupported dynamic relocation table")
                targets.extend(offsets(tag(addr), tag(size), encoding))
            elif tag(size):
                raise ValueError("dynamic relocation table has no address")
        if tag(23) is not None:
            encoding = {7: RELA, 17: REL}.get(tag(20))
            if encoding is None or tag(2) is None:
                raise ValueError("unsupported PLT relocation table")
            targets.extend(offsets(tag(23), tag(2), encoding))
        elif tag(2):
            raise ValueError("PLT relocation table has no address")
        return any(
            segment.address <= address < segment.address + segment.memory_size
            for segment in self.loads if segment.flags & 1
            for address in targets
        )

    def symbols(self, names):
        wanted = {name.encode("utf-8"): name for name in names}
        result = {}
        tables = [(i, s) for i, s in enumerate(self.sections) if s.kind == 2]
        if len(tables) != 1:
            raise ValueError("expected one static symbol table")
        table_index, table = tables[0]
        if (table.entry_size != SYMBOL.size or table.size % SYMBOL.size
                or not 0 < table.link < len(self.sections)):
            raise ValueError("invalid static symbol table")
        strings = self.sections[table.link]
        if strings.kind != 3:
            raise ValueError("invalid static string table")
        names = self.span(strings.offset, strings.size)
        for index, (name_offset, info, _, shndx, value, size) in enumerate(
                SYMBOL.iter_unpack(self.span(table.offset, table.size))):
            if info & 15 != 2 or shndx == 0:
                continue
            end = names.find(b"\0", name_offset)
            if end < 0:
                raise ValueError("invalid static symbol name")
            name = wanted.get(names[name_offset:end])
            if name is None:
                continue
            if name in result:
                raise ValueError(f"ambiguous defined function {name}")
            result[name] = self.function(table_index, index, shndx, value, size)
        return result

    def function(self, table, index, shndx, address, size):
        if not index or not 0 < shndx < min(0xff00, len(self.sections)) or not size:
            raise ValueError("expected a defined, sized STT_FUNC")
        section = self.sections[shndx]
        if section.kind != 1 or section.flags & 0x807 != 0x6:
            raise ValueError("expected allocated, executable, nonwritable PROGBITS")
        relative = address
        if self.artifact["kind"] != "relocatable":
            relative -= section.address
        if not 0 <= relative < relative + size <= section.size:
            raise ValueError("symbol extent outside its section")
        offset = section.offset + relative
        if self.artifact["kind"] != "relocatable":
            segment, mapped_offset = self.linked_offset(address, size)
            if segment.flags & 3 != 1 or mapped_offset != offset:
                raise ValueError("symbol section and read-only executable segment disagree")
        return {
            "extent": {"sha256": self.artifact["sha256"], "symbolTable": table,
                       "symbolIndex": index, "sectionIndex": shndx, "fileOffset": offset,
                       "address": address, "size": size},
            "bytes": list(self.span(offset, size)),
            "hasRelocation": self.text_relocated or shndx in self.relocated_sections,
        }
