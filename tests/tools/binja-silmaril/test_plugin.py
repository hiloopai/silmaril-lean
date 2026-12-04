"""Exercise the Silmaril plugin with public-API-shaped Binary Ninja doubles."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
import importlib.util
from itertools import count
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
PLUGIN = ROOT / "tools/binja-silmaril"
sys.path.insert(0, str(PLUGIN))

from silmaril_bn.mapping import FileMapping
from silmaril_bn.runner import export_view, find_elf_staged, run_layout
from silmaril_bn.schema import LAYOUT, PAGES, PARTITION, Span, normalize

TOKENS = SimpleNamespace(TextToken=0, AnnotationToken=9)
RAW_BYTES = bytes(0x80)
IDS = count()


@dataclass
class InstructionTextToken:
    type: int
    text: str


@dataclass
class DisassemblyTextLine:
    tokens: list
    address: int | None = None


@dataclass
class LinearDisassemblyLine:
    type: int
    function: object
    block: object
    contents: DisassemblyTextLine
    view: object


@dataclass
class LegacyLinearDisassemblyLine:
    type: int
    function: object
    block: object
    contents: DisassemblyTextLine


class RenderLayer:
    registered = []

    @classmethod
    def register(cls):
        cls.registered.append(cls.name)

    def apply_to_flow_graph(self, graph):
        for node in graph.nodes:
            if node.basic_block:
                node.lines = self.apply_to_block(node.basic_block, node.lines)


class FlowGraph:
    def __init__(self):
        self.nodes = []
        self.is_addressable = False

    def append(self, node):
        self.nodes.append(node)


class FlowGraphNode:
    def __init__(self, graph):
        self.graph = graph
        self.lines = []
        self.edges = []
        self.basic_block = None

    def add_outgoing_edge(self, branch, target):
        self.edges.append((branch, target))


class TagType:
    def __init__(self, name, icon):
        self.name, self.icon, self.id = name, icon, str(next(IDS))


class Tag:
    def __init__(self, tag_type, text):
        self.type, self.data, self.id = tag_type, text, str(next(IDS))


@dataclass
class Symbol:
    raw_name: str
    address: int


@dataclass
class Segment:
    data_offset: int
    data_length: int
    start: int
    end: int


class BinaryView:
    def __init__(self, kind, blob, segments=(), symbols=(), rebase=0, missing_forward=False):
        self.view_type, self.bytes = kind, blob
        self.segments = list(segments)
        self.original_image_base = 0x400000
        self.image_base = self.original_image_base + rebase
        self.missing_forward = missing_forward
        self.start = 0
        self.symbols = defaultdict(list)
        for symbol in symbols:
            self.symbols[symbol.raw_name].append(symbol)
        self.metadata, self.tag_types, self.comments = {}, {}, {}
        self.tags = []
        self.file = None

    def __len__(self):
        return len(self.bytes)

    def read(self, addr, length):
        return self.bytes[addr:addr + length]

    def get_address_for_data_offset(self, off):
        if not self.missing_forward:
            for s in self.segments:
                if s.data_offset <= off < s.data_offset + s.data_length:
                    return s.start + off - s.data_offset
        return None

    def get_segment_at(self, addr):
        return next((s for s in self.segments if s.start <= addr < s.end), None)

    def get_data_offset_for_address(self, addr):
        s = self.get_segment_at(addr)
        if s is not None and addr < s.start + s.data_length:
            return s.data_offset + addr - s.start
        return None

    def is_valid_offset(self, addr):
        return self.get_segment_at(addr) is not None

    def store_metadata(self, key, value):
        self.metadata[key] = value

    def query_metadata(self, key):
        return self.metadata[key]

    def remove_metadata(self, key):
        self.metadata.pop(key, None)

    def create_tag_type(self, name, icon):
        tag_type = TagType(name, icon)
        self.tag_types[name] = tag_type
        return tag_type

    def get_tag_type(self, name):
        return self.tag_types.get(name)

    def tags_by_type(self, tag_type):
        return [(addr, tag) for addr, tag in self.tags if tag.type == tag_type]

    def remove_tag_type(self, name):
        self.tags = [(addr, tag) for addr, tag in self.tags if tag.type.name != name]
        self.tag_types.pop(name)

    def add_tag(self, addr, name, data, user=True):
        self.tags.append((addr, Tag(self.tag_types[name], data)))

    def get_tags(self, auto=None):
        return list(self.tags)

    def remove_user_data_tag(self, addr, tag):
        self.tags.remove((addr, tag))

    def get_comment_at(self, addr):
        return self.comments.get(addr, "")

    def set_comment_at(self, addr, text):
        self.comments[addr] = text


def make_views(blob=RAW_BYTES, loads=(), symbols=(), **kwargs):
    raw = BinaryView("Raw", blob)
    elf = BinaryView("ELF", blob, loads, symbols, **kwargs)
    views = {"Raw": raw, "ELF": elf}
    file = SimpleNamespace(raw=raw, original_filename="", existing_views=list(views), get_view_of_type=views.get)
    raw.file = elf.file = file
    return raw, elf


def layout_document():
    def sym(name, value, index, shndx=1):
        return dict(table=".symtab", index=index, name=name, value=value, size=1, info=2, other=0, shndx=shndx)

    return {
        "schema": LAYOUT,
        "file": {"path": "mock.elf", "size": len(RAW_BYTES)},
        "header": {"type": 3, "entry": 0x400010},
        "segments": [dict(index=0, kind=1, offset=0, filesz=0x40, vaddr=0x400000, memsz=0x50)],
        "sections": [
            dict(index=1, name=".text", kind=1, offset=0x10, size=0x20, addr=0x400010, file_backed=True),
            dict(index=2, name=".symtab", kind=2, offset=0x50, size=8, addr=0, file_backed=True),
            dict(index=3, name=".bss", kind=8, offset=0x40, size=0x10, addr=0x400040, file_backed=False),
        ],
        "regions": [
            dict(kind="section", name=".text", offset=0x10, length=0x20, section_index=1),
            dict(kind="section", name=".symtab", offset=0x50, length=8, section_index=2),
        ],
        "symbols": [sym("match", 0x400010, 1), sym("mismatch", 0x400014, 2),
                    sym("only", 0x400018, 3), sym("imported", 0, 4, 0)],
        "coverage": [
            dict(offset=0, length=0x10, kind="layout_decoded"),
            dict(offset=0x10, length=0x20, kind="section_payload"),
            dict(offset=0x30, length=0x20, kind="zero_pad"),
            dict(offset=0x50, length=8, kind="section_payload"),
            dict(offset=0x58, length=0x28, kind="nonzero_gap"),
        ],
    }


def pages_document():
    base = layout_document()
    kinds = {"layout_decoded": "decoded", "section_payload": "raw", "zero_pad": "zeros", "nonzero_gap": "unknown"}
    theorems = []
    for kind, windows in [("parses", []), ("layout", []), ("part", [[0x10, 4]]), ("zeros", [[0x30, 0x20]])]:
        theorems.append(dict(
            decl=f"Pinned.hello.{kind}", kind=kind, part="body/1" if kind == "part" else None,
            kernelOnly=True, axioms=["Quot.sound"] if kind == "part" else [],
            windows=windows, statement=f"theorem {kind} : True", file="Pinned/Hello.lean",
            line=42, status="checked",
        ))
    return {
        "schema": PAGES, "path": base["file"]["path"], "size": len(RAW_BYTES), "sha256": sha256(RAW_BYTES).hexdigest(),
        "header": base["header"], "segments": [dict(s, idx=s["index"], type="LOAD") for s in base["segments"]],
        "sections": [dict(s, idx=s["index"], fileBytes=s["size"] if s["file_backed"] else 0)
                     for s in base["sections"]],
        "symbols": [dict(s, idx=s["index"], type="FUNC", bind="LOCAL") for s in base["symbols"]],
        "theorems": theorems,
        "coverage": [[r["offset"], r["length"], kinds[r["kind"]]] for r in base["coverage"]],
    }


def partition_document():
    root = dict(id=0, parent=None, order=0, kind="file", name="root", offset=0, length=len(RAW_BYTES),
                rel_offset=0, first_token=0, token_count=3, leaf=False, provenance="structural", meta={})
    tokens, nodes = [], [root]
    for i, (off, length, kind) in enumerate([(0, 0x10, "elf_header"), (0x10, 0x30, "section"), (0x40, 0x40, "padding")]):
        tokens.append(dict(id=i, kind=kind, name=kind, offset=off, length=length, node=i + 1))
        nodes.append(dict(root, id=i + 1, parent=0, order=i, kind=kind, name=kind, offset=off,
                          length=length, rel_offset=off, first_token=i, token_count=1, leaf=True))
    return {
        "schema": PARTITION, "input": dict(label="mock.elf", length=len(RAW_BYTES), sha256=sha256(RAW_BYTES).hexdigest()),
        "tokens": tokens, "cst_nodes": nodes,
        "views": [
            dict(id=0, view="segment", name="phdr0:PT_LOAD", file_offset=0, file_length=0x40, vaddr=0x400000,
                 mem_length=0x50, nobits=False, relation="overlay", node=None, meta={"p_type": 1}),
            dict(id=1, view="section", name=".text", file_offset=0x10, file_length=0x30, vaddr=0x400010,
                 mem_length=0x30, nobits=False, relation="tree", node=2, meta={"shndx": 1, "sh_type": 1}),
            dict(id=2, view="symbol", name="alias", file_offset=0x10, file_length=4, vaddr=0x400010,
                 mem_length=4, nobits=False, relation="within", node=2, alias_of=1,
                 meta={"table": ".symtab", "index": 2}),
        ],
    }


class PluginTests(unittest.TestCase):
    def setUp(self):
        mock = ModuleType("binaryninja")
        for cls in (BinaryView, TagType, Tag, FlowGraph, FlowGraphNode, RenderLayer,
                    LinearDisassemblyLine, DisassemblyTextLine, InstructionTextToken, Symbol):
            setattr(mock, cls.__name__, cls)
        mock.InstructionTextTokenType = TOKENS
        mock.RenderLayerDefaultEnableState = SimpleNamespace(DisabledByDefaultRenderLayerDefaultEnableState=0)
        mock.BranchType = SimpleNamespace(UnconditionalBranch=0)
        self.mock = mock
        patcher = patch.dict(sys.modules, binaryninja=mock)
        patcher.start()
        self.addCleanup(patcher.stop)
        from silmaril_bn import annotator, graphs, render_layer
        self.annotator, self.graphs, self.layer = annotator, graphs, render_layer.SilmarilRenderLayer()
        self.addCleanup(annotator._cache.clear)

    def assertGraphSize(self, graph, nodes, edges):
        self.assertTrue(graph.is_addressable)
        self.assertEqual(len(graph.nodes), nodes)
        self.assertEqual(sum(len(node.edges) for node in graph.nodes), edges)

    def test_normalize_three_schemas(self):
        layout, pages, partition = map(normalize, (layout_document(), pages_document(), partition_document()))
        self.assertEqual(layout.sections[2].span.length, 0)
        self.assertEqual(layout.symbols[1].info, 2)
        self.assertEqual([x.kind for x in pages.coverage], ["decoded", "raw", "zero_pad", "raw", "unknown"])
        self.assertEqual(pages.theorems[2].group, "PartIs")
        self.assertEqual(pages.theorems[2].windows, (Span(0x10, 4),))
        self.assertEqual(pages.theorems[2].axioms, ("Quot.sound",))
        self.assertEqual(partition.tokens[1].node, partition.cst_nodes[2].id)
        self.assertEqual(partition.views[-1].alias_of, 1)
        self.assertEqual(partition.segments[0].kind, 1)
        self.assertEqual(partition.symbols[0].name, "alias")
        malformed = layout_document()
        malformed["coverage"][1]["offset"] += 1
        with self.assertRaisesRegex(ValueError, "file partition"):
            normalize(malformed)

    def test_mapping_splits_at_file_bounds_and_handles_rebase(self):
        artifact = normalize(layout_document())
        raw, elf = make_views(loads=[Segment(0, 0x40, 0x401000, 0x401050)], rebase=0x1000, missing_forward=True)
        mapping = FileMapping(elf, artifact)
        self.assertEqual(mapping.offset_to_address(0x10), 0x401010)
        self.assertIsNone(mapping.offset_to_address(0x40))
        self.assertIsNone(mapping.offset_to_address(0x50))
        self.assertIsNone(mapping.address_to_offset(0x401045))
        self.assertEqual(mapping.address_to_offset(0x401010), 0x10)
        self.assertEqual(
            [(p.span, p.address) for p in mapping.split(Span(0x30, 0x20))],
            [(Span(0x30, 0x10), 0x401030), (Span(0x40, 0x10), None)],
        )
        self.assertEqual(FileMapping(raw, artifact).offset_to_address(0x50), 0x50)
        _, custom = make_views(loads=[Segment(0x50, 8, 0x600000, 0x600008)])
        self.assertEqual(FileMapping(custom, artifact).offset_to_address(0x50), 0x600000)

    def test_symbol_diff_reannotate_and_clear_ownership(self):
        raw, elf = make_views(
            loads=[Segment(0, 0x40, 0x400000, 0x400050)],
            symbols=[Symbol("match", 0x400010), Symbol("mismatch", 0x400015)],
        )
        annotate = self.annotator.annotate_views
        elf.create_tag_type("Silmaril Symbol Diff", "U")
        elf.add_tag(0x400010, "Silmaril Symbol Diff", "user tag")
        original = elf.tags[0]
        elf.set_comment_at(0x400010, "user note")
        annotate(elf, pages_document())
        a = [tag.data for _, tag in elf.tags if tag.type.name == "Silmaril Symbol Diff"]
        self.assertEqual(len(a), 3)
        self.assertTrue(any("Address mismatch: mismatch" in x for x in a))
        self.assertTrue(any("Silmaril-only: only" in x for x in a))
        self.assertEqual(sum(t.type.name == "Silmaril Symbol Diff" for _, t in raw.tags), 2)
        proof = elf.get_comment_at(0x400010)
        for text in ("user note", "PartIs", "body/1", "Quot.sound", "kernelOnly: True", "Pinned/Hello.lean:42",
                     "theorem part : True"):
            self.assertIn(text, proof)
        self.assertIsNone(elf.get_tag_type("Silmaril Nonzero Gap"))
        count_before = (len(raw.tags), len(elf.tags))
        annotate(raw, pages_document())
        self.assertEqual((len(raw.tags), len(elf.tags)), count_before)
        self.assertEqual(elf.get_comment_at(0x400010), proof)
        elf.set_comment_at(0x400010, proof + "\n\npost-load user note")
        for bv in (raw, elf):
            self.annotator.clear_annotations(bv)
            self.assertIsNone(self.annotator.loaded_artifact(bv))
            self.assertEqual(bv.metadata, {})
        self.assertEqual(raw.tags, [])
        self.assertEqual(elf.tags, [original])
        self.assertEqual(elf.get_comment_at(0x400010), "user note\n\npost-load user note")

    def test_render_layers_and_graphs(self):
        raw, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)])
        self.annotator.annotate_views(elf, layout_document())
        self.assertGraphSize(self.graphs.layout_graph(self.annotator.loaded_artifact(raw)), 11, 10)
        self.assertGraphSize(self.graphs.layout_graph(self.annotator.loaded_artifact(elf)), 12, 11)
        self.annotator.annotate_views(elf, pages_document())
        # A fresh cache reads the persisted sidecar.
        self.annotator._cache.clear()
        line = DisassemblyTextLine([InstructionTextToken(TOKENS.TextToken, "nop")], 0x400010)
        linear = LinearDisassemblyLine(0, None, None, line, elf)
        decorated, = self.layer.apply_to_linear_view_object(None, None, None, [linear])
        self.assertEqual(len(line.tokens), 1)
        self.assertIn("raw · .text · 1 theorem(s), axioms Quot.sound", decorated.contents.tokens[-1].text)
        graph = FlowGraph()
        node = FlowGraphNode(graph)
        node.basic_block = SimpleNamespace(view=elf)
        node.lines = [line]
        graph.append(node)
        self.layer.apply_to_flow_graph(graph)
        self.assertEqual(node.lines, [decorated.contents])
        self.assertGraphSize(self.graphs.provenance_graph(self.annotator.loaded_artifact(elf)), 9, 8)
        self.annotator.annotate_views(elf, partition_document())
        self.assertGraphSize(self.graphs.cst_graph(self.annotator.loaded_artifact(elf)), 4, 3)

    def test_wrong_input_and_in_memory_export(self):
        raw, elf = make_views(b"x" + RAW_BYTES[1:])
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.annotator.annotate_views(elf, pages_document())
        self.assertEqual(raw.tags, [])
        with export_view(elf) as path:
            self.assertEqual(path.read_bytes(), raw.bytes)
        self.assertFalse(path.exists())

    def test_older_linear_layer_uses_function_or_block_context(self):
        _, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)])
        self.annotator.annotate_views(elf, layout_document())
        line = DisassemblyTextLine([InstructionTextToken(TOKENS.TextToken, "nop")], 0x400010)
        for function, block in ((SimpleNamespace(view=elf), None), (None, SimpleNamespace(view=elf))):
            original = LegacyLinearDisassemblyLine(0, function, block, line)
            rendered, = self.layer.apply_to_linear_view_object(None, None, None, [original])
            self.assertIsInstance(rendered, LegacyLinearDisassemblyLine)
            self.assertIn(".text", rendered.contents.tokens[-1].text)
            self.assertEqual(len(original.contents.tokens), 1)
        missing_context = LegacyLinearDisassemblyLine(0, None, None, line)
        rendered, = self.layer.apply_to_linear_view_object(None, None, None, [missing_context])
        self.assertIs(rendered, missing_context)

    def test_4_1_api_without_image_bases_tag_lookup_or_graph_addressability(self):
        class LegacyView(BinaryView):
            @property
            def tags_by_type(self):
                raise AttributeError("tags_by_type")

        class LegacyFlowGraph:
            def __init__(self):
                self.nodes = []

            def append(self, node):
                self.nodes.append(node)

        raw, _ = make_views()
        elf = LegacyView("ELF", RAW_BYTES, [Segment(0, 0x40, 0x401000, 0x401050)])
        elf.file = raw.file
        del elf.image_base, elf.original_image_base
        self.annotator.annotate_views(elf, pages_document())
        state = self.annotator.loaded_artifact(elf)
        self.assertEqual(state.mapping.rebase, 0x1000)
        self.assertEqual(state.mapping.offset_to_address(0x10), 0x401010)
        with patch.object(self.graphs.bn, "FlowGraph", LegacyFlowGraph):
            self.assertEqual(len(self.graphs.provenance_graph(state).nodes), 9)
        self.annotator.clear_annotations(elf)
        self.assertEqual(elf.tags, [])
        self.assertEqual(elf.metadata, {})

    def test_headless_cli_writes_annotated_database(self):
        from contextlib import contextmanager, redirect_stdout
        from io import StringIO
        from silmaril_bn.annotate_bndb import main

        raw, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)])

        def save(path):
            self.assertTrue(raw.tags and elf.tags)
            Path(path).write_bytes(b"test database")
            return True

        @contextmanager
        def load(path):
            self.assertEqual(Path(path).read_bytes(), RAW_BYTES)
            yield elf

        elf.create_database = save
        self.mock.load = load
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(StringIO()):
            binary, sidecar, database = (Path(temp) / n for n in ("file.elf", "sidecar.json", "view.bndb"))
            binary.write_bytes(RAW_BYTES)
            sidecar.write_text(json.dumps(layout_document()))
            self.assertEqual(main([str(binary), "--json", str(sidecar), "--out", str(database)]), 0)
            self.assertEqual(database.read_bytes(), b"test database")

    def test_plugin_entry_registers_commands_setting_and_layer(self):
        commands, settings = [], {}
        self.mock.BackgroundTaskThread = object
        self.mock.PluginCommand = SimpleNamespace(register=lambda name, *_: commands.append(name))
        self.mock.Settings = lambda: SimpleNamespace(
            register_group=lambda *_: None,
            register_setting=lambda key, value: settings.update({key: json.loads(value)}),
        )
        spec = importlib.util.spec_from_file_location("silmaril", PLUGIN / "__init__.py")
        package = importlib.util.module_from_spec(spec)
        with patch.dict(sys.modules, silmaril=package), patch.object(RenderLayer, "registered", []):
            spec.loader.exec_module(package)
            self.assertEqual(RenderLayer.registered, ["Silmaril"])
        self.assertEqual(settings["silmaril.elfStagedPath"]["type"], "string")
        self.assertEqual(commands, [
            r"Silmaril\Run elf-staged on Current File", r"Silmaril\Load Silmaril JSON Sidecar...",
            r"Silmaril\Show Structure / Proof FlowGraph", r"Silmaril\Clear Silmaril Annotations",
        ])
        del self.mock.RenderLayer
        messages = []
        self.mock.log_info = messages.append
        commands.clear()
        package = importlib.util.module_from_spec(spec)
        with patch.dict(sys.modules, silmaril=package):
            spec.loader.exec_module(package)
        self.assertEqual(len(commands), 4)
        self.assertIn("require Binary Ninja 5.0 or later", messages[0])

    def test_real_export_to_annotations_layer_and_layout_graph(self):
        executable = ROOT / ".lake/build/bin/elf-staged"
        if not executable.is_file():
            self.skipTest("build elf-staged to run the native integration test")
        fixture = ROOT / "examples/dyn/pinned/hello-gcc"
        # Finder/Dock launch environment, with no elan or checkout entries in PATH.
        with patch.dict(os.environ, PATH="/usr/bin:/bin"):
            document = run_layout(fixture, find_elf_staged(str(executable)))
        artifact = normalize(document)
        self.assertEqual(artifact.schema, LAYOUT)
        self.assertEqual(artifact.size, fixture.stat().st_size)
        self.assertEqual({s.table for s in artifact.symbols}, {".symtab", ".dynsym"})
        names = {section.name: section for section in artifact.sections}
        self.assertEqual(names[".bss"].span.length, 0)
        self.assertEqual({row.kind for row in artifact.coverage}, {"layout_decoded", "section_payload", "zero_pad"})
        rebased = 0x100000
        loads = [Segment(s.span.offset, s.span.length, s.vaddr + rebased, s.vaddr + rebased + s.memsz)
                 for s in artifact.segments if s.kind == 1]
        raw, elf = make_views(fixture.read_bytes(), loads, rebase=rebased)
        self.annotator.annotate_views(elf, document)
        state = self.annotator.loaded_artifact(elf)
        text = names[".text"]
        self.assertEqual(state.mapping.offset_to_address(text.span.offset), text.addr + rebased)
        for name in (".symtab", ".shstrtab"):
            off = names[name].span.offset
            self.assertIsNone(state.mapping.offset_to_address(off))
            self.assertTrue(any(addr == off and name in tag.data for addr, tag in raw.tags))
        self.assertTrue(any(addr == text.addr + rebased and ".text" in tag.data for addr, tag in elf.tags))
        raw_text = DisassemblyTextLine([InstructionTextToken(TOKENS.TextToken, "bytes")], names[".symtab"].span.offset)
        line = LinearDisassemblyLine(0, None, None, raw_text, raw)
        rendered, = self.layer.apply_to_linear_view_object(None, None, None, [line])
        self.assertIn(".symtab", rendered.contents.tokens[-1].text)
        expected = 5 + len(artifact.segments) + len(artifact.regions) + len({c.kind for c in artifact.coverage})
        self.assertGraphSize(self.graphs.layout_graph(state), expected, expected - 1)

        # The layout reader skips e_ident padding. A changed byte there should
        # change the classification of that gap while preserving the partition.
        with tempfile.TemporaryDirectory() as tmp:
            changed = Path(tmp) / "gap.elf"
            data = bytearray(fixture.read_bytes())
            data[9] = 1
            changed.write_bytes(data)
            gap = next(c for c in normalize(run_layout(changed, executable)).coverage if c.span.offset == 9)
            self.assertEqual((gap.kind, gap.span), ("nonzero_gap", Span(9, 7)))
        text_output = subprocess.check_output([executable, "layout", fixture], text=True)
        self.assertIn("segments (PT_LOAD):", text_output)
        self.assertIn(".text: PROGBITS", text_output)


if __name__ == "__main__":
    unittest.main()
