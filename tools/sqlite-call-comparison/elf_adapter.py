"""Load #5497 evidence and independent ELF/DWARF coordinates."""

from collections import defaultdict
import heapq
import posixpath
import re

from elftools.dwarf.ranges import BaseAddressEntry, RangeEntry
from elftools.elf.elffile import ELFFile


FUNCTION_TYPES = {"STT_FUNC", "STT_GNU_IFUNC", "STT_LOOS"}
ALLOC = 2
CLONE = re.compile(r"(?:\.(?:isra|constprop|part)\.\d+|\.cold(?:\.\d+)?)+$")


def function_symbols(elf):
    result = set()
    for symbol in elf.get_section_by_name(".symtab").iter_symbols():
        entry = symbol.entry
        if isinstance(entry.st_shndx, int) and entry.st_info.type in FUNCTION_TYPES:
            section = elf.get_section(entry.st_shndx)
            result.add((entry.st_value, entry.st_size, section.name, symbol.name,
                        entry.st_info.type, entry.st_info.bind, entry.st_other.visibility))
    return result


def allocated_sections(elf):
    return {
        section.name: (
            section["sh_addr"], section["sh_size"], section["sh_flags"],
            section["sh_type"], None if section["sh_type"] == "SHT_NOBITS" else section.data(),
        )
        for section in elf.iter_sections()
        if section["sh_flags"] & ALLOC and section.name != ".note.gnu.build-id"
    }


def check_debug_companion(pinned, companion):
    # The build ID can change with debug emission. Compare allocated contents,
    # their addresses, and the defined function table independently.
    with pinned.open("rb") as a, companion.open("rb") as b:
        runtime, debug = ELFFile(a), ELFFile(b)
        if allocated_sections(runtime) != allocated_sections(debug):
            raise ValueError("DWARF companion differs in allocated sections")
        if function_symbols(runtime) != function_symbols(debug):
            raise ValueError("DWARF companion differs in defined function symbols")
        return {
            "allocated_sections_equal_except_build_id": len(allocated_sections(runtime)),
            "defined_function_symbols_equal": len(function_symbols(runtime)),
        }


def text(value):
    return value.decode("utf-8", "replace") if isinstance(value, bytes) else value


def inherited(die, field):
    # Follow a declaration or abstract instance when the concrete DIE omits it.
    todo, visited = [die], set()
    while todo:
        current = todo.pop()
        if current.offset in visited:
            continue
        visited.add(current.offset)
        if attr := current.attributes.get(field):
            return current, attr
        for ref in ("DW_AT_specification", "DW_AT_abstract_origin"):
            if ref in current.attributes:
                todo.append(current.get_DIE_from_attribute(ref))
    return None, None


class UnitDebug:
    def __init__(self, dwarf, unit):
        self.unit = unit
        self.line_program = dwarf.line_program_for_CU(unit)
        self.top = unit.get_top_DIE()
        self.folder = text(self.top.attributes["DW_AT_comp_dir"].value)
        self.main = self.absolute(text(self.top.attributes["DW_AT_name"].value), self.folder)
        self.range_lists = dwarf.range_lists()
        self.base = self.top.attributes.get("DW_AT_low_pc")
        self.is_v5 = self.line_program.header.version >= 5

    @staticmethod
    def absolute(path, base):
        return posixpath.normpath(posixpath.join(base, path))

    def file(self, index):
        if not self.is_v5 and index == 0:
            return None
        entries = self.line_program.header.file_entry
        index = index if self.is_v5 else index - 1
        if index >= len(entries):
            return None
        entry = entries[index]
        dirs = self.line_program.header.include_directory
        directory = self.folder
        if entry.dir_index:
            dir_index = entry.dir_index if self.is_v5 else entry.dir_index - 1
            directory = self.absolute(text(dirs[dir_index]), self.folder)
        path = self.absolute(text(entry.name), directory)
        return "sqlite3.c" if path == self.main else path

    def spans(self, die):
        attributes = die.attributes
        low, high = attributes.get("DW_AT_low_pc"), attributes.get("DW_AT_high_pc")
        if low and high:
            end = high.value if high.form == "DW_FORM_addr" else low.value + high.value
            return [(low.value, end)] if low.value < end else []
        if "DW_AT_ranges" not in attributes:
            return []
        base = self.base.value if self.base else 0
        result = []
        for entry in self.range_lists.get_range_list_at_offset(attributes["DW_AT_ranges"].value, self.unit):
            if isinstance(entry, BaseAddressEntry):
                base = entry.base_address
            elif isinstance(entry, RangeEntry) and entry.begin_offset < entry.end_offset:
                offset = 0 if entry.is_absolute else base
                result.append((offset + entry.begin_offset, offset + entry.end_offset))
        return sorted(result)

    def declaration(self, die):
        values = {}
        for key in ("name", "linkage_name", "decl_file", "decl_line", "decl_column"):
            owner, attr = inherited(die, f"DW_AT_{key}")
            if attr:
                if key == "decl_file" and owner.cu != self.unit:
                    raise ValueError("cross-CU SQLite declaration needs a file table")
                values[key] = self.file(attr.value) if key == "decl_file" else text(attr.value)
        return values

    def call_point(self, die):
        attrs = die.attributes
        if "DW_AT_call_file" not in attrs or "DW_AT_call_line" not in attrs:
            return None
        column = attrs.get("DW_AT_call_column")
        return {
            "file": self.file(attrs["DW_AT_call_file"].value),
            "line": attrs["DW_AT_call_line"].value,
            "column": column.value if column else None,
        }

    def lines(self):
        previous = None
        for entry in self.line_program.get_entries():
            state = entry.state
            if state is None:
                continue
            if previous is not None and previous.address < state.address:
                yield (previous.address, state.address, {
                    "file": self.file(previous.file),
                    "line": previous.line,
                    "column": previous.column or None,
                    "discriminator": previous.discriminator,
                })
            previous = None if state.end_sequence else state

    def functions(self):
        pending = [(self.top, None, 0)]
        while pending:
            die, parent, depth = pending.pop()
            if die.tag in {"DW_TAG_subprogram", "DW_TAG_inlined_subroutine"}:
                spans = self.spans(die)
                if spans:
                    inlined = die.tag == "DW_TAG_inlined_subroutine"
                    root = parent if inlined else None
                    depth = depth + 1 if inlined else 0
                    row = {
                        "id": f"{die.offset:x}",
                        "declaration": self.declaration(die),
                        "spans": spans,
                        "inline": inlined,
                        "parent": root,
                        "depth": depth,
                        "call_point": self.call_point(die) if inlined else None,
                    }
                    yield row
                    parent = row["id"]
            pending.extend((child, parent, depth) for child in reversed(list(die.iter_children())))


def active_at(intervals, addresses):
    """Yield the values of half-open intervals covering each queried address."""
    pending = sorted(intervals, key=lambda interval: interval[:2])
    active = []
    index = 0
    for address in sorted(set(addresses)):
        while index < len(pending) and pending[index][0] <= address:
            _, end, value = pending[index]
            heapq.heappush(active, (end, index, value))
            index += 1
        while active and active[0][0] <= address:
            heapq.heappop(active)
        yield address, [value for _, _, value in sorted(active)]


def debug_info(path, addresses, source_md5):
    with path.open("rb") as stream:
        dwarf = ELFFile(stream).get_dwarf_info()
        units = [
            unit for unit in dwarf.iter_CUs()
            if "DW_AT_name" in unit.get_top_DIE().attributes
            and posixpath.basename(text(unit.get_top_DIE().attributes["DW_AT_name"].value)) == "sqlite3.c"
        ]
        if len(units) != 1:
            raise ValueError(f"expected one SQLite DWARF unit in {path}, got {len(units)}")
        debug = UnitDebug(dwarf, units[0])
        checksums = {
            bytes(row["DW_LNCT_MD5"]).hex()
            for index, row in enumerate(debug.line_program.header.get("file_names") or [])
            if "DW_LNCT_MD5" in row and debug.file(index) == "sqlite3.c"
        }
        if checksums and checksums != {source_md5}:
            raise ValueError("SQLite DWARF line-table checksum differs from the source")
        functions = list(debug.functions())
        lines = dict(active_at(debug.lines(), addresses))
    inline_ranges = [
        (begin, end, row["id"])
        for row in functions if row["inline"] for begin, end in row["spans"]
    ]
    return functions, lines, dict(active_at(inline_ranges, addresses)), sorted(checksums)


def read_inventory(graph, evidence, digest, binary_path, component):
    tag, (identity, node_rows, site_rows) = graph
    evidence_identity = [evidence[key] for key in ("artifact_sha256", "model_id", "scope_id")]
    if tag != "silmaril/call-graph/v1" or identity != evidence_identity or identity[0] != digest:
        raise ValueError("ELF, v1 graph and inventory evidence provenance disagree")
    labels = dict(node_rows)
    site_keys = [tuple(row[:2]) for row in site_rows]
    if list(labels) != sorted(labels) or len(labels) != len(node_rows):
        raise ValueError("v1 node rows must be ordered and unique")
    if site_keys != sorted(set(site_keys)):
        raise ValueError("v1 site rows must be ordered and unique")

    with binary_path.open("rb") as stream:
        symbols = defaultdict(set)
        for address, size, section, name, *_ in function_symbols(ELFFile(stream)):
            if size:
                symbols[(address, address + size, section)].add(name)
    regions = {row["node"]: row for row in evidence["regions"]}
    transfers = {
        (row["caller"], row["site"]): row for row in evidence["transfers"]
        if row["disposition"] != "local-branch"
    }
    if (len(regions) != len(evidence["regions"]) or not regions.keys() <= labels.keys()
            or len(transfers) != sum(row["disposition"] != "local-branch" for row in evidence["transfers"])
            or set(transfers) != set(site_keys)):
        raise ValueError("v1 sites differ from inventory transfer sidecar")

    nodes, sites = {}, {}
    for node, label in labels.items():
        region = regions.get(node)
        if region and node.split(":", 1)[-1] != region["start"]:
            raise ValueError(f"region entry address differs from graph key at {node}")
        names = []
        if node.startswith("import:") and region is None:
            kind = "dynamic-symbol"
        elif region and node.startswith("plt:"):
            kind = "plt"
        elif region and node.startswith("va:"):
            span = (int(region["start"], 16), int(region["end"], 16), region["section"])
            names = sorted(symbols.get(span, ()))
            kind = "function-symbol-span" if names else "linker-region"
            if names and " | ".join(names) != label:
                raise ValueError(f"function symbol names disagree for {node}")
        else:
            raise ValueError(f"invalid decoded region or endpoint {node}")
        nodes[node] = {
            "id": node, "label": label, "kind": kind,
            "symbol_names": names, "region": region,
            "component": component(label) if kind == "function-symbol-span" else kind,
        }
    for caller, site, kind, mode, hints in site_rows:
        if caller not in regions or not set(hints) <= nodes.keys() or hints != sorted(set(hints)):
            raise ValueError(f"invalid graph references at {caller}/{site}")
        if kind not in {"call", "tail", "import", "unknown"} or mode not in {"open", "finite"}:
            raise ValueError(f"invalid graph policy at {caller}/{site}")
        region = regions[caller]
        if not region["start"] <= site < region["decoded_end"]:
            raise ValueError(f"site is outside its decoded region at {caller}/{site}")
        transfer = transfers[caller, site]
        prefix = {"region-entry": "va:", "plt-entry": "plt:"}.get(transfer["disposition"])
        if prefix and (not transfer["direct_target"] or hints != [prefix + transfer["direct_target"]]):
            raise ValueError(f"entry hint differs from direct destination at {caller}/{site}")
        sites[caller, site] = {
            **transfer, "kind": kind, "mode": mode, "target_hints": hints,
        }
    return nodes, sites
