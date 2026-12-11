"""Normalize the producer formats without importing Binary Ninja."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from graphlib import CycleError, TopologicalSorter
import json
from pathlib import Path

LAYOUT = "silmaril.elf-staged.layout.v1"
PAGES = "silmaril.elf-pages.v1"
PARTITION = "silmaril.region-partition.v0"
PARSE_TREE = "silmaril.parse-tree.v1"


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
    coverage: str = ""
    meta: dict = field(default_factory=dict)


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
    vaddr: int | None
    mem_length: int | None
    nobits: bool
    relation: str
    node: int | None
    alias_of: int | None
    meta: dict


@dataclass(frozen=True)
class Morphism:
    source: str
    target: str
    kind: str
    span: Span
    label: str
    retention: dict | str | None

    @property
    def description(self):
        arrow = f"{self.source} → {self.target}"
        return f"{arrow} · {self.label}" if self.label else arrow


@dataclass(frozen=True)
class Wire:
    id: str
    object: str
    span: Span
    kind: str
    retention: dict | str | None = None


@dataclass(frozen=True)
class ProcessBox:
    id: str
    op: str
    kind: str
    label: str
    inputs: tuple[str, ...]
    outputs: tuple[str, ...]
    span: Span
    retention: dict | str | None = None


@dataclass(frozen=True)
class ProcessDiagram:
    category: str
    monoidal: str
    inputs: tuple[str, ...]
    outputs: tuple[str, ...]
    wires: tuple[Wire, ...]
    boxes: tuple[ProcessBox, ...]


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
    format: str = "elf"
    morphisms: tuple[Morphism, ...] = ()
    byte_exact: bool = False
    process_diagram: ProcessDiagram | None = None

    @property
    def overlays(self):
        return self.views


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
    theorems = _theorems(data, size)
    return SilmarilArtifact(
        schema, path, size, sha256=data.get("sha256"), header=data["header"],
        segments=tuple(segments), sections=tuple(sections), symbols=symbols,
        regions=tuple(regions), coverage=coverage, theorems=theorems,
        unparsed_symbol_tables=tuple(data.get("unparsed_symbol_tables", ())),
    )


def _theorems(data, size):
    return tuple(
        Theorem(
            r["decl"], r["kind"], r.get("part"),
            tuple(_span(o, n, size) for o, n in r.get("windows", ())),
            tuple(r.get("axioms", ())), r.get("kernelOnly", False), r.get("statement"),
            r.get("line"), r.get("file", ""), r.get("status", ""),
        )
        for r in data.get("theorems", ())
    )


def _view(row, index, size, legacy):
    meta = row.get("meta") or {}
    if legacy:
        kind = row["view"]
        span = _span(row["file_offset"], row["file_length"], size)
    else:
        kind = row["kind"]
        span = _span(row["offset"], row["length"], size)
    return View(
        row.get("id", index), kind, row["name"], span, row.get("vaddr", meta.get("vaddr")),
        row.get("mem_length", meta.get("mem_length")), row.get("nobits", meta.get("nobits", False)),
        row.get("relation", "overlay"), row.get("node"), row.get("alias_of"), meta,
    )


def _elf_overlays(views):
    segments, sections, symbols = [], [], []
    for v in views:
        if v.vaddr is None or v.mem_length is None:
            continue
        meta = v.meta
        if v.kind == "segment" and "p_type" in meta:
            segments.append(Segment(meta.get("index", v.id), meta["p_type"], v.name, v.span, v.vaddr, v.mem_length))
        elif v.kind == "section" and {"shndx", "sh_type"} <= meta.keys():
            sections.append(Section(meta["shndx"], v.name, meta["sh_type"], v.span, v.vaddr, v.mem_length))
        elif v.kind == "symbol" and {"table", "index"} <= meta.keys():
            symbols.append(Symbol(meta["table"], meta["index"], v.name, v.vaddr, v.mem_length,
                                  meta.get("shndx"), meta.get("info"), meta.get("other")))
    return tuple(segments), tuple(sections), tuple(symbols)


def _process_diagram(data, size):
    def strings(values):
        if not isinstance(values, list) or any(not isinstance(v, str) or not v for v in values):
            raise ValueError("Process ports must be arrays of wire IDs")
        return tuple(values)

    def text(row, key):
        value = row[key]
        if not isinstance(value, str) or not value:
            raise ValueError(f"Expected a nonempty process {key}")
        return value

    wires = tuple(
        Wire(text(r, "id"), text(r, "object"), _span(r["offset"], r["length"], size),
             text(r, "kind"), r.get("retention")) for r in data["wires"]
    )
    boxes = tuple(
        ProcessBox(text(r, "id"), text(r, "op"), text(r, "kind"), text(r, "label"),
                   strings(r["inputs"]), strings(r["outputs"]), _span(r["offset"], r["length"], size),
                   r.get("retention")) for r in data["boxes"]
    )
    inputs, outputs = strings(data["inputs"]), strings(data["outputs"])
    by_id = {w.id: w for w in wires}
    if len(by_id) != len(wires) or len({b.id for b in boxes}) != len(boxes):
        raise ValueError("Duplicate process wire or box ID")

    producers = {}
    consumers = set()

    def produce(ids, producer):
        for wire_id in ids:
            if wire_id not in by_id or wire_id in producers:
                raise ValueError(f"Invalid or duplicate producer for process wire {wire_id}")
            producers[wire_id] = producer

    produce(inputs, None)
    for box in boxes:
        produce(box.outputs, box.id)
        for wire_id in box.inputs:
            if wire_id not in by_id or wire_id in consumers:
                raise ValueError(f"Unknown or multiply consumed process wire {wire_id}")
            consumers.add(wire_id)
        _check_process_box(box, by_id)

    if by_id.keys() != producers.keys():
        raise ValueError("Every process wire must have a producer")
    if len(set(outputs)) != len(outputs) or set(outputs) != by_id.keys() - consumers:
        raise ValueError("Process outputs must list exactly the unconsumed wires")

    order = TopologicalSorter({b.id: {producers[w] for w in b.inputs if producers[w] is not None}
                               for b in boxes})
    try:
        list(order.static_order())
    except CycleError as exc:
        raise ValueError("Process boxes must form an acyclic diagram") from exc
    return ProcessDiagram(text(data, "category"), text(data, "monoidal"), inputs, outputs, wires, boxes)


def _check_process_box(box, wires):
    n_in, n_out = len(box.inputs), len(box.outputs)
    if box.op == "morphism" and n_in and n_out:
        return
    if box.op == "discard" and (n_in, n_out) == (1, 0):
        return
    if box.op in ("copy", "split") and n_in == 1 and n_out >= 2:
        source = wires[box.inputs[0]]
        if box.op == "copy":
            if all((wires[w].object, wires[w].span) == (source.object, source.span) for w in box.outputs):
                return
            raise ValueError("Process copy outputs must match the copied wire")
        cursor = source.span.offset
        for wire_id in box.outputs:
            span = wires[wire_id].span
            if span.offset != cursor:
                raise ValueError("Process split must partition its input span")
            cursor = span.end
        if cursor == source.span.end:
            return
        raise ValueError("Process split must reach the end of its input span")
    raise ValueError(f"Invalid process operation or arity for {box.op}")


def _partition(data, size, path, schema):
    legacy = schema == PARTITION
    kinds = {
        "padding": "zero_pad", "gap": "nonzero_gap", "elf_header": "structural",
        "program_header": "structural", "section_header": "structural",
    }
    nodes = tuple(
        CSTNode(r["id"], r["parent"], r.get("order", i), r["kind"], r["name"],
                _span(r["offset"], r["length"], size), r.get("provenance", r.get("coverage", "")),
                r.get("rel_offset", 0), r["first_token"], r["token_count"], r.get("leaf", False), r.get("meta", {}))
        for i, r in enumerate(data["cst_nodes"])
    )
    leaf_ids = {r.id for r in nodes} - {r.parent for r in nodes}
    if not legacy:
        nodes = tuple(replace(n, leaf=n.id in leaf_ids and n.token_count == 1) for n in nodes)
    leaf_tokens = {n.first_token: n.id for n in nodes if n.leaf}
    tokens = tuple(
        Token(r.get("id", i), r.get("node", leaf_tokens.get(i)), r["kind"], r["name"],
              _span(r["offset"], r["length"], size), r.get("digest"),
              r.get("coverage", kinds.get(r["kind"], "section_payload")), r.get("meta", {}))
        for i, r in enumerate(data["tokens"])
    )
    if len({n.id for n in nodes}) != len(nodes) or (nodes and sum(n.parent is None for n in nodes) != 1):
        raise ValueError("Expected a CST with unique nodes and one root")
    views = tuple(_view(v, i, size, legacy) for i, v in enumerate(data.get("views", ())))
    descriptor = data["input"] if legacy else data["file"]
    detected = "elf" if any(_elf_overlays(views)) else "unknown"
    format = data.get("format", descriptor.get("format", detected)) if legacy else data["format"]
    segments, sections, symbols = _elf_overlays(views) if format == "elf" else ((), (), ())
    regions = tuple(Region(v.kind, v.name, v.span, v.meta.get("shndx") if format == "elf" else None)
                    for v in views if v.span.length and v.kind != "segment")
    primary = tuple(Coverage(t.span, t.coverage) for t in tokens)
    if legacy:
        coverage = primary
    else:
        coverage = tuple(Coverage(_span(r["offset"], r["length"], size), r["kind"]) for r in data["coverage"])
        _check_cst(nodes, tokens, size)
        token_cursor = 0
        for run in coverage:
            while token_cursor < len(tokens) and tokens[token_cursor].span.offset < run.span.end:
                token = tokens[token_cursor]
                if token.span.end > run.span.end or token.coverage != run.kind:
                    raise ValueError("Coverage classes disagree with the primary tokens")
                token_cursor += 1
    morphisms = tuple(
        Morphism(r["source"], r["target"], r["kind"], _span(r["offset"], r["length"], size),
                 r.get("label", ""), r.get("retention"))
        for r in data.get("morphisms", ())
    )
    return SilmarilArtifact(
        schema, path, size, sha256=descriptor.get("sha256"), header=data.get("header", {}),
        segments=segments, sections=sections, symbols=symbols, regions=regions,
        coverage=coverage, theorems=_theorems(data, size), tokens=tokens, cst_nodes=nodes, views=views,
        format=format, morphisms=morphisms, byte_exact=data.get("byte_exact") is True,
        process_diagram=_process_diagram(data["process_diagram"], size) if "process_diagram" in data else None,
    )


def _check_cst(nodes, tokens, size):
    cursor = 0
    for token in tokens:
        if token.span.offset != cursor or not token.span.length:
            raise ValueError("Tokens must be an ordered, positive-length file partition")
        cursor = token.span.end
    if cursor != size:
        raise ValueError("Tokens must reach the end of the file")
    if not nodes:
        if size:
            raise ValueError("Expected a CST for a non-empty file")
        return
    root = next(n for n in nodes if n.parent is None)
    if (root.span, root.first_token, root.token_count) != (Span(0, size), 0, len(tokens)):
        raise ValueError("The CST root must cover the whole file")
    children = {n.id: [] for n in nodes}
    seen = set()
    for node in nodes:
        if node.parent is not None:
            if node.parent not in seen:
                raise ValueError("CST parents must precede their children")
            children[node.parent].append(node)
        seen.add(node.id)
        if (node.first_token < 0 or node.token_count < 0
                or node.first_token + node.token_count > len(tokens)):
            raise ValueError("Invalid CST token range")
    for node in nodes:
        cursor, index = node.span.offset, node.first_token
        for child in children[node.id]:
            if (cursor, index) != (child.span.offset, child.first_token):
                raise ValueError("CST children must partition their parent")
            cursor, index = child.span.end, index + child.token_count
        if node.leaf:
            token = tokens[node.first_token]
            if token.node != node.id or token.span != node.span:
                raise ValueError("Each CST leaf must own its primary token")
        elif (cursor, index) != (node.span.end, node.first_token + node.token_count):
            raise ValueError("CST children must cover their parent")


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
            artifact = _partition(data, data["input"]["length"], data["input"]["label"], schema)
        elif schema == PARSE_TREE:
            artifact = _partition(data, data["file"]["size"], data["file"]["path"], schema)
        else:
            raise ValueError(f"Unsupported Silmaril schema {schema!r}")
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError(f"Malformed {schema} sidecar: {exc}") from exc
    if (type(artifact.size) is not int or artifact.size < 0 or not isinstance(artifact.path, str)
            or not isinstance(artifact.format, str) or not artifact.format):
        raise ValueError("Invalid input file description")
    cursor = 0
    for row in artifact.coverage:
        if row.span.offset != cursor or row.span.length <= 0:
            raise ValueError("Coverage must be an ordered, positive-length file partition")
        cursor = row.span.end
    if cursor != artifact.size:
        raise ValueError("Coverage must reach the end of the file")
    return artifact


def email_structure(artifact):
    """Return the nonempty section windows in Email wire order."""
    nodes = {"header_block", "header_body_separator", "body", "boundary", "preamble", "epilogue"}
    overlays = {"mime_part", "attachment", "transfer_payload"}
    kinds = {n.id: n.kind for n in artifact.cst_nodes}
    rows = [n for n in artifact.cst_nodes
            if n.kind in nodes and n.span.length and kinds.get(n.parent) != n.kind]
    rows.extend(v for v in artifact.overlays if v.kind in overlays and v.span.length)
    seen = set()
    for row in sorted(rows, key=lambda r: (r.span.offset, -r.span.length)):
        key = (row.kind, row.name, row.span)
        if key not in seen:
            seen.add(key)
            yield row


def load_document(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))
