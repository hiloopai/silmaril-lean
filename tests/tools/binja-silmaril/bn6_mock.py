"""Binary Ninja 6.0.10905 test doubles for the API surface used by Silmaril."""

from __future__ import annotations

from contextlib import contextmanager
from copy import copy, deepcopy
import ctypes
from dataclasses import dataclass
from enum import IntEnum, IntFlag
from itertools import count
from pathlib import Path
import sys
from types import SimpleNamespace


_IDS = count(1)


class InstructionTextTokenType(IntEnum):
    TextToken = 0
    AnnotationToken = 9


class LinearDisassemblyLineType(IntEnum):
    CodeDisassemblyLineType = 2
    DataVariableLineType = 3


class BranchType(IntEnum):
    UnconditionalBranch = 0
    TrueBranch = 1
    FalseBranch = 2


class MetadataStoreFlag(IntFlag):
    MetadataStoreEphemeral = 0
    MetadataStorePersistent = 1
    MetadataStoreMarksAnalysisChanged = 2


@dataclass
class InstructionTextToken:
    type: InstructionTextTokenType
    text: str
    value: int = 0
    size: int = 0
    operand: int = 0xffffffff
    address: int = 0

    def __post_init__(self):
        InstructionTextTokenType(self.type)
        assert isinstance(self.text, str)


class DisassemblyTextLine:
    def __init__(self, tokens, address=None, il_instr=None, color=None, tags=None, type_info=None):
        assert isinstance(tokens, list) and all(isinstance(token, InstructionTextToken) for token in tokens)
        assert address is None or isinstance(address, int)
        self.tokens, self.address, self.il_instruction = tokens, address, il_instr
        self.highlight, self.tags, self.type_info = color, [] if tags is None else tags, type_info

    def _to_core_struct(self):
        # Linear View assigns address directly to a uint64. The graph setter
        # has its own serialization path with a fallback for None.
        return SimpleNamespace(addr=ctypes.c_uint64(self.address).value, tokens=list(self.tokens))


class LinearDisassemblyLine:
    def __init__(self, line_type, func, block, contents, view=None):
        assert isinstance(contents, DisassemblyTextLine)
        self.type, self.function, self.block, self.contents = line_type, func, block, contents
        self.view = func.view if view is None and func is not None else view

    def _to_core_struct(self):
        return SimpleNamespace(view=None if self.view is None else self.view.handle,
                               contents=self.contents._to_core_struct())


class RenderLayer:
    registered = []

    @classmethod
    def register(cls):
        cls.registered.append(cls.name)

    def apply_to_flow_graph(self, graph):
        for node in graph.nodes:
            lines = node.lines
            if isinstance(node.basic_block, BasicBlock):
                lines = self.apply_to_block(node.basic_block, lines)
            node.lines = lines


class FlowGraph:
    def __init__(self, handle=None):
        self.nodes = []
        self.is_addressable = False

    def append(self, node):
        assert isinstance(node, FlowGraphNode) and node._graph is self
        self.nodes.append(node)
        return len(self.nodes) - 1


class FlowGraphNode:
    def __init__(self, graph=None, handle=None):
        if graph is None:
            raise ValueError("flow graph node must be associated with a graph")
        self._graph = graph
        self._lines = []
        self.outgoing_edges = []
        self.basic_block = None

    @property
    def lines(self):
        return [copy(line) for line in self._lines]

    @lines.setter
    def lines(self, lines):
        if isinstance(lines, str):
            lines = lines.split("\n")
        result = []
        for line in lines:
            if isinstance(line, str):
                line = DisassemblyTextLine([InstructionTextToken(InstructionTextTokenType.TextToken, line)])
            if not isinstance(line, DisassemblyTextLine):
                line = DisassemblyTextLine(line)
            # Match FlowGraphNode.lines; None becomes the first token address or 0.
            address = line.address
            if address is None:
                address = line.tokens[0].address if line.tokens else 0
            result.append(DisassemblyTextLine(list(line.tokens), address, line.il_instruction, line.highlight))
        self._lines = result

    def add_outgoing_edge(self, edge_type, target, style=None):
        assert isinstance(target, FlowGraphNode)
        if target not in self._graph.nodes:
            raise ValueError("Target of edge has not been added to the owning graph")
        self.outgoing_edges.append((BranchType(edge_type), target))


@dataclass
class BasicBlock:
    view: BinaryView


class TagType:
    def __init__(self, name, icon):
        self.name, self.icon, self.id = name, icon, str(next(_IDS))


class Tag:
    def __init__(self, tag_type, data):
        self.type, self.data, self.id = tag_type, data, str(next(_IDS))


@dataclass
class TagReference:
    addr: int
    tag: Tag
    user: bool
    data: bool = True


@dataclass
class CoreSymbol:
    raw_bytes: bytes
    address: int

    @property
    def raw_name(self):
        return self.raw_bytes.decode("utf-8")


class SymbolType(IntEnum):
    DataSymbol = 1


class SegmentFlag(IntFlag):
    SegmentReadable = 4


class SectionSemantics(IntEnum):
    ReadOnlyDataSectionSemantics = 1
    ReadWriteDataSectionSemantics = 2


@dataclass(frozen=True)
class Type:
    kind: str
    width: int
    element: Type | None = None
    count: int = 0

    @staticmethod
    def char():
        return Type("char", 1)

    @staticmethod
    def int(width, signed=True):
        return Type("int" if signed else "uint", width)

    @staticmethod
    def array(element, count):
        return Type("array", element.width * count, element, count)


def Symbol(kind, addr, raw_name=None):
    if raw_name is None:
        raw_name = kind
    else:
        assert kind == SymbolType.DataSymbol
    return CoreSymbol(raw_name.encode(), addr)


@dataclass
class Segment:
    data_offset: int
    data_length: int
    start: int
    end: int


class FileMetadata:
    def __init__(self, views, original_filename=""):
        self._views = views
        self.original_filename = original_filename
        self.closed = False
        self.undo_depth = 0
        self.view_requests = []
        self.database_contents = None

    @property
    def raw(self):
        view = self._views.get("Raw")
        return copy(view) if view is not None else None

    @property
    def existing_views(self):
        return list(self._views)

    def get_view_of_type(self, name):
        assert isinstance(name, str)
        self.view_requests.append(name)
        view = self._views.get(name)
        return copy(view) if view is not None else None

    def create_database(self, filename, progress_func=None, settings=None):
        assert isinstance(filename, str)
        if self.database_contents is None:
            return False
        Path(filename).write_bytes(self.database_contents)
        return True

    @contextmanager
    def undoable_transaction(self):
        self.undo_depth += 1
        try:
            yield "test-undo-token"
        finally:
            self.undo_depth -= 1

    def close(self):
        self.closed = True


class ViewType:
    def __init__(self, view_class):
        self.view_class = view_class

    def create(self, raw):
        view = self.view_class(raw)
        raw.file._views[view.view_type] = view
        assert view.init()
        return view

    def open(self, path):
        raw = BinaryView("Raw", Path(path).read_bytes())
        raw.file = FileMetadata({"Raw": raw}, str(path))
        raw.file.database_contents = b"mock EML database"
        return self.create(raw)


class BinaryView:
    def __init__(self, kind=None, blob=None, segments=(), symbols=(), rebase=0, missing_forward=False,
                 start=0, *, file_metadata=None, parent_view=None):
        if parent_view is not None:
            kind, blob = self.name, parent_view._bytes
        self._handle = next(_IDS)
        self.view_type, self._bytes, self.start = kind, blob, start
        self.segments = list(segments)
        self.original_image_base = 0x400000
        self.image_base = self.original_image_base + rebase
        self.missing_forward = missing_forward
        self._symbols = {}
        for sym in symbols:
            try:
                name = sym.raw_name
            except UnicodeDecodeError:
                name = sym.raw_bytes.decode("charmap")
            self._symbols.setdefault(name, []).append(sym)
        self._metadata, self._tag_types, self._comments = {}, {}, {}
        self._tag_refs, self.reports = [], []
        self.file = file_metadata
        self.parse_only = False
        self.data_vars, self.sections, self.auto_symbols = {}, {}, []
        self.segment_flags = []

    @classmethod
    def register(cls):
        sys.modules["binaryninja"].BinaryViewType[cls.name] = ViewType(cls)

    def add_auto_segment(self, start, length, data_offset, data_length, flags):
        assert isinstance(flags, SegmentFlag)
        self.segments.append(Segment(data_offset, data_length, start, start + length))
        self.segment_flags.append(flags)

    def add_auto_section(self, name, start, length, semantics):
        assert name not in self.sections and length > 0 and isinstance(semantics, SectionSemantics)
        self.sections[name] = (start, length, semantics)

    def define_data_var(self, address, type):
        assert address >= 0 and type.width > 0
        assert not any(address < off + t.width and off < address + type.width
                       for off, t in self.data_vars.items())
        self.data_vars[address] = type

    define_auto_data_var = define_data_var

    def define_auto_symbol(self, symbol):
        assert isinstance(symbol, CoreSymbol)
        self.auto_symbols.append(symbol)
        self._symbols.setdefault(symbol.raw_name, []).append(symbol)

    @property
    def handle(self):
        if self._handle is None:
            raise ReferenceError("BinaryView has been disposed")
        return self._handle

    def __eq__(self, other):
        if not isinstance(other, self.__class__):
            return NotImplemented
        return self.handle == other.handle

    def __hash__(self):
        return hash(self.handle)

    def __bool__(self):
        return True

    def __enter__(self):
        return self

    def __exit__(self, type, value, traceback):
        self._handle = None
        self.file.close()

    @property
    def length(self):
        return len(self._bytes)

    @property
    def symbols(self):
        return self._symbols

    def read(self, addr, length):
        if addr < 0 or length < 0:
            raise ValueError("length and address must both be positive")
        offset = addr - self.start
        return self._bytes[offset:offset + length] if offset >= 0 else b""

    def get_address_for_data_offset(self, offset):
        if not self.missing_forward:
            for seg in self.segments:
                if seg.data_offset <= offset < seg.data_offset + seg.data_length:
                    return seg.start + offset - seg.data_offset
        return None

    def get_segment_at(self, addr):
        return next((seg for seg in self.segments if seg.start <= addr < seg.end), None)

    def get_data_offset_for_address(self, address):
        seg = self.get_segment_at(address)
        if seg is not None and address < seg.start + seg.data_length:
            return seg.data_offset + address - seg.start
        return None

    def is_valid_offset(self, addr):
        return self.get_segment_at(addr) is not None

    def store_metadata(self, key, md, flags=MetadataStoreFlag.MetadataStorePersistent |
                       MetadataStoreFlag.MetadataStoreMarksAnalysisChanged, isAuto=None):
        assert isinstance(key, str) and isinstance(flags, (MetadataStoreFlag, bool))
        # Silmaril persists JSON strings, a supported Metadata value.
        assert isinstance(md, str)
        self._metadata[key] = md

    @property
    def metadata(self):
        return deepcopy(self._metadata)

    def query_metadata(self, key):
        assert isinstance(key, str)
        return self._metadata[key]

    def remove_metadata(self, key):
        assert isinstance(key, str)
        self._metadata.pop(key, None)

    def create_tag_type(self, name, icon):
        assert isinstance(name, str) and isinstance(icon, str)
        tag_type = TagType(name, icon)
        self._tag_types[name] = tag_type
        return tag_type

    def get_tag_type(self, name):
        assert isinstance(name, str)
        return self._tag_types.get(name)

    def tags_by_type(self, tag_type):
        assert isinstance(tag_type, TagType)
        return [(ref.addr, ref.tag) for ref in self._tag_refs if ref.tag.type.id == tag_type.id]

    def remove_tag_type(self, tag_type):
        assert isinstance(tag_type, str)
        self._tag_refs[:] = [ref for ref in self._tag_refs if ref.tag.type.name != tag_type]
        self._tag_types.pop(tag_type, None)

    def add_tag(self, addr, tag_type_name, data, user=True):
        assert isinstance(addr, int) and isinstance(data, str) and isinstance(user, bool)
        tag_type = self.get_tag_type(tag_type_name)
        if tag_type is not None:
            # 6.0.10905 adds a user data reference even when the tag's user flag is false.
            self._tag_refs.append(TagReference(addr, Tag(tag_type, data), user=True))

    def get_tags(self, auto=None):
        assert auto is None or isinstance(auto, bool)
        return [(ref.addr, ref.tag) for ref in self._tag_refs
                if ref.data and (auto is None or ref.user == (not auto))]

    @property
    def tags(self):
        return self.get_tags()

    def remove_user_data_tag(self, addr, tag):
        assert isinstance(addr, int) and isinstance(tag, Tag)
        self._tag_refs[:] = [ref for ref in self._tag_refs
                             if not (ref.user and ref.data and ref.addr == addr and ref.tag.id == tag.id)]

    def get_comment_at(self, addr):
        assert isinstance(addr, int)
        return self._comments.get(addr, "")

    def set_comment_at(self, addr, comment):
        assert isinstance(addr, int) and isinstance(comment, str)
        self._comments[addr] = comment

    def create_database(self, filename, progress_func=None, settings=None):
        return self.file.create_database(filename, progress_func, settings)

    def show_graph_report(self, title, graph):
        assert isinstance(title, str) and isinstance(graph, FlowGraph)
        self.reports.append((title, graph))

    def undoable_transaction(self):
        return self.file.undoable_transaction()


def make_views(blob, loads=(), symbols=(), *, raw_start=0, **kwargs):
    raw = BinaryView("Raw", blob, start=raw_start)
    elf = BinaryView("ELF", blob, loads, symbols, **kwargs)
    file = FileMetadata({"Raw": raw, "ELF": elf})
    raw.file = elf.file = file
    return raw, elf
