#!/usr/bin/env python3
"""Generate a sparse Lean HDD store or compare it with canonical regeneration."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import tempfile
import tomllib
from typing import BinaryIO, TextIO

from blake3 import blake3

from geometry import Layout, Tile
from render_lean import Binding, render_file, render_tree

SCHEMA = "silmaril.lean-hdd"
SCHEMA_VERSION = 1
STORE = "Store.toml"
REGISTRY = "Registry.jsonl"
BLOCK_SIZE = 64 * 1024
NAME = re.compile(r"[A-Z][A-Za-z0-9_]*")


def toml_value(value: str | int) -> str:
    if isinstance(value, int):
        return str(value)
    return json.dumps(value, ensure_ascii=False).replace("\x7f", r"\u007f")


@dataclass(frozen=True)
class Options:
    name: str
    page_size: int
    leaf_bytes: int
    fanout: int
    layout: str
    source_id: str
    provenance: dict[str, str]

    def __post_init__(self) -> None:
        if not NAME.fullmatch(self.name):
            raise ValueError("store name must start with an ASCII capital and contain only ASCII letters, digits or underscores")
        if not self.source_id:
            raise ValueError("source identity must be nonempty")

    @property
    def module(self) -> str:
        return f"Generated.LeanHdd.{self.name}"


@dataclass(frozen=True)
class Page:
    index: int
    value: int
    byte_size: int
    nonzero_bytes: int
    digest: str

    @property
    def declaration(self) -> str:
        return f"page_{self.index:08d}"


@dataclass(frozen=True)
class Node:
    tile: Tile
    module: str
    height: int
    nonzero_pages: int
    nonzero_bytes: int

    @property
    def kind(self) -> str:
        return "branch" if self.tile.level else "leaf"

    def path(self, suffix: str) -> Path:
        return Path(*self.module.split(".")).with_suffix(suffix)


class StoreWriter:
    """Consume tiles in source order and retain metadata only for the current path."""

    def __init__(self, source: BinaryIO, output: Path, registry: TextIO, options: Options, layout: Layout):
        self.source = source
        self.output = output
        self.registry = registry
        self.options = options
        self.layout = layout
        self.digest = blake3()

    def range_fields(self, start: int, stop: int) -> dict[str, str | int]:
        byte_start, byte_stop = self.layout.byte_range(start, stop)
        return {"start_page": start, "end_page": stop, "start_byte": byte_start, "end_byte": byte_stop}

    def fields(self, stream: TextIO, fields: dict[str, str | int]) -> None:
        for key, value in fields.items():
            stream.write(f"{key} = {toml_value(value)}\n")

    def index(self, node: Node, kind: str, theorems: list[str], bindings: list[Binding]) -> None:
        fields = {"kind": kind, "module": node.module, "source_path": node.path(".lean").as_posix(),
                  "metadata_path": STORE if kind == "root" else node.path(".toml").as_posix(),
                  **self.range_fields(node.tile.start, node.tile.stop),
                  "theorems": [f"{node.module}.{name}" for name in theorems],
                  "bindings": [{"kind": binding.kind, "start_page": binding.start_page,
                                "end_page": binding.start_page + (1 << binding.height),
                                "theorem": f"{node.module}.{binding.name}",
                                **({"target": binding.target} if binding.target else {})}
                               for binding in bindings]}
        self.registry.write(json.dumps(fields, ensure_ascii=True, separators=(",", ":")) + "\n")

    def lean_file(self, node: Node, children: list[Node]) -> TextIO:
        path = self.output / node.path(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        stream = path.open("w", encoding="utf-8", newline="\n")
        stream.write("module\n\npublic import Silmaril.Machine.HDD.Thms\n")
        for child in children:
            stream.write(f"public import {child.module}\n")
        stream.write(f"\n@[expose] public section\n\nnamespace {node.module}\n\nopen Silmaril Silmaril.Machine.HDD\n\n")
        return stream

    def metadata(self, node: Node, path: Path, kind: str):
        stream = path.open("w", encoding="utf-8", newline="\n")
        byte_start, byte_stop = self.layout.byte_range(node.tile.start, node.tile.stop)
        self.fields(stream, {
            "schema": SCHEMA, "schema_version": SCHEMA_VERSION, "kind": kind,
            "name": node.module.rsplit(".", 1)[-1], "module": node.module,
            "source_path": node.path(".lean").as_posix(), "level": node.tile.level,
            "height": node.height,
            **self.range_fields(node.tile.start, node.tile.stop), "exact_byte_size": byte_stop - byte_start,
            "nonzero_page_count": node.nonzero_pages, "nonzero_byte_count": node.nonzero_bytes,
        })
        return stream

    def ranges(self, stream: TextIO, start: int, stop: int,
               entries: list[tuple[int, int, dict[str, str | int]]]) -> None:
        if start == stop and not entries:
            stream.write("ranges = []\n")
        for entry_start, entry_stop, fields in entries:
            if start < entry_start:
                stream.write("\n[[ranges]]\n")
                self.fields(stream, {"kind": "zero", **self.range_fields(start, entry_start)})
            stream.write("\n[[ranges]]\n")
            self.fields(stream, {**fields, **self.range_fields(entry_start, entry_stop)})
            start = entry_stop
        if start < stop:
            stream.write("\n[[ranges]]\n")
            self.fields(stream, {"kind": "zero", **self.range_fields(start, stop)})

    def leaf(self, tile: Tile, *, keep_empty: bool = False) -> Node | None:
        pages: list[Page] = []
        digest = blake3()
        for index in range(tile.start, tile.stop):
            start, stop = self.layout.byte_range(index, index + 1)
            data = self.source.read(stop - start)
            if len(data) != stop - start:
                raise ValueError("source length changed while generating")
            self.digest.update(data)
            digest.update(data)
            count = len(data) - data.count(0)
            if count:
                pages.append(Page(index, int.from_bytes(data, "little"), len(data), count,
                                  blake3(data).hexdigest()))
        if not pages and not keep_empty:
            return None

        height = (max(1, tile.stop - tile.start) - 1).bit_length() if keep_empty else self.layout.leaf_height
        node = Node(tile, f"{self.options.module}.{tile.name}", height, len(pages),
                    sum(page.nonzero_bytes for page in pages))
        with self.lean_file(node, []) as stream:
            sectors = []
            for page in pages:
                sector = f"sector_{page.index:08d}"
                stream.write(f"def {page.declaration} : Nat := 0x{page.value:x}\n"
                             f"def {sector} : Sector {self.layout.page_log} :=\n"
                             f"  PackedNat.ofNatLt {page.declaration} (by decide +kernel)\n\n")
                sectors.append(Binding("source", page.index, 0, f"{node.module}.{sector}"))
            bindings = render_tree(stream, self.layout.page_log, tile.start, height, sectors)
            stream.write(f"end {node.module}\n")
        with self.metadata(node, self.output / node.path(".toml"), "leaf_blob") as stream:
            self.fields(stream, {"blake3": digest.hexdigest()})
            self.ranges(stream, tile.start, tile.stop, [
                (page.index, page.index + 1, {
                    "kind": "page", "declaration": f"{node.module}.{page.declaration}",
                    "exact_byte_size": page.byte_size, "blake3": page.digest,
                    "nonzero_byte_count": page.nonzero_bytes,
                }) for page in pages
            ])
        self.index(node, "leaf_blob", [], bindings)
        return node

    def children(self, tile: Tile) -> list[Node]:
        children = []
        for child in self.layout.child_tiles(tile):
            node = self.leaf(child) if child.level == 0 else self.branch(child)
            if node is not None:
                children.append(node)
        return children

    def child_ranges(self, stream: TextIO, tile: Tile, children: list[Node]) -> None:
        self.ranges(stream, tile.start, tile.stop, [
            (child.tile.start, child.tile.stop, {
                "kind": "leaf_blob" if child.kind == "leaf" else "branch",
                "name": child.tile.name, "module": child.module,
                "metadata_path": child.path(".toml").as_posix(),
            }) for child in children
        ])

    def tree_node(self, tile: Tile, module: str, height: int, children: list[Node]) -> Node:
        return Node(tile, module, height, sum(child.nonzero_pages for child in children),
                    sum(child.nonzero_bytes for child in children))

    def render_node(self, stream: TextIO, node: Node, children: list[Node]) -> list[Binding]:
        return render_tree(stream, self.layout.page_log, node.tile.start, node.height, [
            Binding("child", child.tile.start, child.height, child.module) for child in children
        ])

    def branch(self, tile: Tile) -> Node | None:
        children = self.children(tile)
        if not children:
            return None
        node = self.tree_node(tile, f"{self.options.module}.{tile.name}", self.layout.height(tile.level), children)
        with self.lean_file(node, children) as stream:
            bindings = self.render_node(stream, node, children)
            stream.write(f"end {node.module}\n")
        with self.metadata(node, self.output / node.path(".toml"), "branch") as stream:
            self.child_ranges(stream, tile, children)
        self.index(node, "branch", [], bindings)
        return node

    def write(self) -> None:
        layout = self.layout
        tile = Tile(layout.root_level, 0, 0, layout.page_count)
        if layout.chosen_mode == "tiny":
            leaf = self.leaf(Tile(0, 0, 0, layout.page_count), keep_empty=True)
            assert leaf is not None
            children = [leaf]
            height = leaf.height
        else:
            children = self.children(tile)
            height = layout.height(tile.level)
        if self.source.read(1):
            raise ValueError("source length changed while generating")
        node = self.tree_node(tile, self.options.module, height, children)
        with self.lean_file(node, children) as stream:
            bindings = self.render_node(stream, node, children)
            theorems = render_file(stream, layout.page_log, height, layout.length)
            stream.write(f"end {node.module}\n")
        with self.metadata(node, self.output / STORE, "store_tree") as stream:
            self.fields(stream, {"blake3": self.digest.hexdigest(), "registry_path": REGISTRY})
            stream.write("theorem_modules = []\n")
            self.child_ranges(stream, tile, children)
            stream.write("\n[layout]\n")
            self.fields(stream, {"mode": layout.chosen_mode, "page_size": layout.page_size,
                                 "page_log": layout.page_log, "leaf_bytes": layout.leaf_bytes,
                                 "fanout": layout.fanout, "effective_fanout": layout.effective_fanout})
            stream.write("\n[zero_tail]\n")
            self.fields(stream, {"start_byte": layout.length, "end_byte": layout.page_count * layout.page_size})
            stream.write("\n[source]\n")
            self.fields(stream, {"identity": self.options.source_id})
            stream.write("\n[provenance]\n")
            for key, value in sorted(self.options.provenance.items()):
                stream.write(f"{toml_value(key)} = {toml_value(value)}\n")
        self.index(node, "root", theorems, bindings)


def generate(source: Path, output: Path, options: Options) -> None:
    if output.exists() or output.is_symlink():
        raise FileExistsError(f"output already exists: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = Path(tempfile.mkdtemp(prefix=f".{output.name}-", dir=output.parent))
    try:
        with source.open("rb") as stream, (temporary / REGISTRY).open("w", encoding="utf-8", newline="\n") as registry:
            status = os.fstat(stream.fileno())
            if not stat.S_ISREG(status.st_mode):
                raise ValueError("source must be a regular file")
            layout = Layout(status.st_size, options.page_size, options.leaf_bytes, options.fanout, options.layout)
            if layout.page_size & (layout.page_size - 1) or layout.leaf_pages & (layout.leaf_pages - 1):
                raise ValueError("HDD page size and leaf page count must be powers of two")
            StoreWriter(stream, temporary, registry, options, layout).write()
            final = os.fstat(stream.fileno())
            if (status.st_size, status.st_mtime_ns, status.st_ctime_ns) != (final.st_size, final.st_mtime_ns, final.st_ctime_ns):
                raise ValueError("source changed while generating")
        temporary.rename(output)
    finally:
        if temporary.exists():
            shutil.rmtree(temporary)


def manifest_options(output: Path) -> Options:
    path = output / STORE
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular {STORE}")
    with path.open("rb") as file:
        manifest = tomllib.load(file)
    try:
        layout = manifest["layout"]
        provenance = manifest["provenance"]
        if (manifest["schema"] != SCHEMA
                or type(manifest["schema_version"]) is not int or manifest["schema_version"] != SCHEMA_VERSION
                or manifest["kind"] != "store_tree"
                or any(type(layout[key]) is not int for key in ("page_size", "leaf_bytes", "fanout"))
                or layout["mode"] not in ("tiny", "hierarchical")
                or not isinstance(provenance, dict)
                or any(not isinstance(value, str) for value in provenance.values())):
            raise ValueError(f"invalid {STORE} schema or generation options")
        return Options(manifest["name"], layout["page_size"], layout["leaf_bytes"], layout["fanout"],
                       layout["mode"], manifest["source"]["identity"], provenance)
    except (KeyError, TypeError) as exc:
        raise ValueError(f"invalid {STORE} generation options") from exc


def compare_trees(actual: Path, expected: Path, prefix: Path = Path()) -> None:
    with os.scandir(actual) as entries:
        for entry in entries:
            if not (expected / entry.name).exists():
                raise ValueError(f"unexpected output path: {prefix / entry.name}")
    with os.scandir(expected) as entries:
        for entry in entries:
            observed = actual / entry.name
            relative = prefix / entry.name
            if observed.is_symlink():
                raise ValueError(f"unexpected symlink: {relative}")
            if entry.is_dir():
                if not observed.is_dir():
                    raise ValueError(f"missing output directory: {relative}")
                compare_trees(observed, Path(entry.path), relative)
                continue
            if not observed.is_file():
                raise ValueError(f"missing output file: {relative}")
            with observed.open("rb") as left, open(entry.path, "rb") as right:
                while block := right.read(BLOCK_SIZE):
                    if block != left.read(len(block)):
                        raise ValueError(f"output bytes differ: {relative}")
                if left.read(1):
                    raise ValueError(f"output bytes differ: {relative}")


def verify(source: Path, output: Path) -> None:
    if output.is_symlink() or not output.is_dir():
        raise ValueError("output must be a store directory")
    options = manifest_options(output)
    with tempfile.TemporaryDirectory(prefix="lean-hdd-verify-") as directory:
        expected = Path(directory) / "store"
        generate(source, expected, options)
        compare_trees(output, expected)


def cli() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    gen = commands.add_parser("generate")
    check = commands.add_parser("verify")
    for command in (gen, check):
        command.add_argument("source", type=Path)
        command.add_argument("output", type=Path)
    gen.add_argument("--name", default="Store")
    gen.add_argument("--page-size", type=int, default=1024)
    gen.add_argument("--leaf-bytes", type=int)
    gen.add_argument("--fanout", type=int, default=8)
    gen.add_argument("--layout", choices=("auto", "tiny", "hierarchical"), default="auto")
    gen.add_argument("--source-id")
    gen.add_argument("--provenance", metavar="KEY=VALUE", action="append", default=[])
    args = parser.parse_args()
    try:
        if args.command == "verify":
            verify(args.source, args.output)
            print("exact generated bytes verified")
        else:
            provenance = {}
            for pair in args.provenance:
                key, sep, value = pair.partition("=")
                if not sep or not key or key in provenance:
                    raise ValueError("provenance requires distinct KEY=VALUE entries")
                provenance[key] = value
            leaf_bytes = args.leaf_bytes
            if leaf_bytes is None:
                leaf_bytes = max(1, BLOCK_SIZE // max(1, args.page_size)) * args.page_size
            options = Options(args.name, args.page_size, leaf_bytes, args.fanout, args.layout,
                              args.source_id if args.source_id is not None else args.source.name, provenance)
            generate(args.source, args.output, options)
        return 0
    except (OSError, ValueError) as exc:
        print(f"lean-hdd: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(cli())
