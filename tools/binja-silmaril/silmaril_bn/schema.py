"""Normalize the producer formats without importing Binary Ninja."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
from pathlib import Path

LAYOUT = "silmaril.elf-staged.layout.v1"
PAGES = "silmaril.elf-pages.v1"
PARTITION = "silmaril.region-partition.v0"


@dataclass(frozen=True)
class Span:
    offset: int
    length: int

    @property
    def end(self):
        return self.offset + self.length

    def label(self):
        return f"file [{self.offset:#x}, {self.end:#x})"


@dataclass(frozen=True)
class Coverage:
    span: Span
    kind: str


@dataclass(frozen=True)
class Region:
    kind: str
    name: str
    span: Span
    section_index: int | None = None


@dataclass(frozen=True)
class Segment:
    index: int
    kind: int
    name: str
    span: Span
    vaddr: int
    memsz: int


@dataclass(frozen=True)
class Section:
    index: int
    name: str
    kind: int
    span: Span
    addr: int
    size: int


@dataclass(frozen=True)
class Symbol:
    table: str
    index: int
    name: str
    value: int
    size: int
    shndx: int | None
    info: int | None = None
    other: int | None = None
    type_name: str | None = None
    binding: str | None = None


@dataclass(frozen=True)
class Theorem:
    decl: str
    kind: str
    part: str | None
    windows: tuple[Span, ...]
    axioms: tuple[str, ...]
    kernel_only: bool
    statement: str | None
    line: int | None
    file: str
    status: str

    @property
    def group(self):
        return {
            "parses": "Parses", "layout": "LayoutIs", "part": "PartIs",
            "symbol": "PartIs", "zeros": "ZerosAt", "contract": "Contract",
        }.get(self.kind, self.kind)


@dataclass(frozen=True)
class Token:
    id: int
    node: int
    kind: str
    name: str
    span: Span
    digest: str | None


@dataclass(frozen=True)
class CSTNode:
    id: int
    parent: int | None
    order: int
    kind: str
    name: str
    span: Span
    provenance: str
    rel_offset: int
    first_token: int
    token_count: int
    leaf: bool
    meta: dict


@dataclass(frozen=True)
class View:
    id: int
    kind: str
    name: str
    span: Span
    vaddr: int
    mem_length: int
    nobits: bool
    relation: str
    node: int | None
    alias_of: int | None
    meta: dict


@dataclass(frozen=True)
class SilmarilArtifact:
    schema: str
    path: str
    size: int
    sha256: str | None = None
    header: dict = field(default_factory=dict)
    segments: tuple[Segment, ...] = ()
    sections: tuple[Section, ...] = ()
    symbols: tuple[Symbol, ...] = ()
    regions: tuple[Region, ...] = ()
    coverage: tuple[Coverage, ...] = ()
    theorems: tuple[Theorem, ...] = ()
    tokens: tuple[Token, ...] = ()
    cst_nodes: tuple[CSTNode, ...] = ()
    views: tuple[View, ...] = ()
    unparsed_symbol_tables: tuple[int, ...] = ()


def _span(offset, length, size, *, clip=False):
    if type(offset) is not int or type(length) is not int or min(offset, length) < 0:
        raise ValueError("Invalid file span")
    if clip:
        return Span(min(offset, size), max(0, min(offset + length, size) - offset))
    if offset + length > size:
        raise ValueError(f"File span [{offset:#x}, {offset + length:#x}) exceeds file size {size:#x}")
    return Span(offset, length)


def _elf(data, schema, size, path):
    pages = schema == PAGES
    index = "idx" if pages else "index"
    segments, sections, regions = [], [], []
    for row in data["segments"]:
        kind = row["kind"]
        name = row.get("type", "PT_LOAD" if kind == 1 else f"p_type {kind:#x}")
        span = _span(row["offset"], row["filesz"], size, clip=True)
        segments.append(Segment(row[index], kind, name, span, row["vaddr"], row["memsz"]))
    for row in data["sections"]:
        length = row["fileBytes"] if pages else row["size"] if row["file_backed"] else 0
        span = _span(row["offset"], length, size, clip=True)
        sections.append(Section(row[index], row["name"], row["kind"], span, row["addr"], row["size"]))
        if pages and span.length:
            regions.append(Region("section", row["name"], span, row[index]))
    if not pages:
        regions = [
            Region(r["kind"], r["name"], _span(r["offset"], r["length"], size), r["section_index"])
            for r in data["regions"]
        ]
    symbols = tuple(
        Symbol(r["table"], r[index], r["name"], r["value"], r["size"], r["shndx"],
               r.get("info"), r.get("other"), r.get("type"), r.get("bind"))
        for r in data["symbols"]
    )
    if pages:
        kinds = {"zeros": "zero_pad"}
        coverage = tuple(Coverage(_span(o, n, size), kinds.get(k, k)) for o, n, k in data["coverage"])
    else:
        coverage = tuple(Coverage(_span(r["offset"], r["length"], size), r["kind"]) for r in data["coverage"])
    theorems = tuple(
        Theorem(
            r["decl"], r["kind"], r["part"], tuple(_span(o, n, size) for o, n in r["windows"]),
            tuple(r["axioms"]), r["kernelOnly"], r["statement"], r["line"], r["file"], r["status"],
        )
        for r in data.get("theorems", ())
    )
    return SilmarilArtifact(
        schema, path, size, sha256=data.get("sha256"), header=data["header"],
        segments=tuple(segments), sections=tuple(sections), symbols=symbols,
        regions=tuple(regions), coverage=coverage, theorems=theorems,
        unparsed_symbol_tables=tuple(data.get("unparsed_symbol_tables", ())),
    )


def _partition(data, size, path):
    tokens = tuple(
        Token(r["id"], r["node"], r["kind"], r["name"], _span(r["offset"], r["length"], size), r.get("digest"))
        for r in data["tokens"]
    )
    nodes = tuple(
        CSTNode(r["id"], r["parent"], r["order"], r["kind"], r["name"], _span(r["offset"], r["length"], size),
                r["provenance"], r["rel_offset"], r["first_token"], r["token_count"], r["leaf"], r["meta"])
        for r in data["cst_nodes"]
    )
    if len({n.id for n in nodes}) != len(nodes) or sum(n.parent is None for n in nodes) != 1:
        raise ValueError("Expected a CST with unique nodes and one root")
    views = tuple(
        View(r["id"], r["view"], r["name"], _span(r["file_offset"], r["file_length"], size),
             r["vaddr"], r["mem_length"], r["nobits"], r["relation"], r["node"], r.get("alias_of"), r["meta"])
        for r in data["views"]
    )
    segments, sections, symbols, regions = [], [], [], []
    for v in views:
        if v.kind == "segment":
            segments.append(Segment(v.id, v.meta["p_type"], v.name, v.span, v.vaddr, v.mem_length))
        if v.kind == "section":
            index = v.meta["shndx"]
            sections.append(Section(index, v.name, v.meta["sh_type"], v.span, v.vaddr, v.mem_length))
        if v.kind == "symbol":
            symbols.append(Symbol(v.meta["table"], v.meta["index"], v.name, v.vaddr, v.mem_length, None))
        if v.kind != "segment" and v.span.length:
            regions.append(Region(v.kind, v.name, v.span, v.meta.get("shndx")))
    kinds = {
        "padding": "zero_pad", "gap": "nonzero_gap", "elf_header": "structural",
        "program_header": "structural", "section_header": "structural",
    }
    coverage = tuple(Coverage(t.span, kinds.get(t.kind, "section_payload")) for t in tokens)
    return SilmarilArtifact(
        PARTITION, path, size, sha256=data["input"]["sha256"], segments=tuple(segments),
        sections=tuple(sections), symbols=tuple(symbols), regions=tuple(regions),
        coverage=coverage, tokens=tokens, cst_nodes=nodes, views=views,
    )


def normalize(data: dict) -> SilmarilArtifact:
    """Read the declared schema. Offsets in the model describe half-open file spans."""
    if not isinstance(data, dict):
        raise ValueError("Expected a Silmaril JSON object")
    schema = data.get("schema")
    try:
        if schema == LAYOUT:
            artifact = _elf(data, schema, data["file"]["size"], data["file"]["path"])
        elif schema == PAGES:
            artifact = _elf(data, schema, data["size"], data["path"])
        elif schema == PARTITION:
            artifact = _partition(data, data["input"]["length"], data["input"]["label"])
        else:
            raise ValueError(f"Unsupported Silmaril schema {schema!r}")
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError(f"Malformed {schema} sidecar: {exc}") from exc
    if type(artifact.size) is not int or artifact.size < 0 or not isinstance(artifact.path, str):
        raise ValueError("Invalid input file description")
    cursor = 0
    for row in artifact.coverage:
        if row.span.offset != cursor or row.span.length <= 0:
            raise ValueError("Coverage must be an ordered, positive-length file partition")
        cursor = row.span.end
    if cursor != artifact.size:
        raise ValueError("Coverage must reach the end of the file")
    return artifact


def load_document(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))
