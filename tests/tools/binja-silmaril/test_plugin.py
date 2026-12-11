"""Exercise the Silmaril plugin with public-API-shaped Binary Ninja doubles."""

from __future__ import annotations

from contextlib import contextmanager, redirect_stderr, redirect_stdout
from copy import copy, deepcopy
from dataclasses import dataclass
from hashlib import sha256
import importlib.util
from io import StringIO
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

from silmaril_bn.mapping import FileMapping, related_views
from silmaril_bn.runner import export_view, find_elf_staged, run_layout, run_parser, run_view
from silmaril_bn.schema import LAYOUT, PAGES, PARTITION, PARSE_TREE, Span, normalize

from bn6_mock import (
    BasicBlock, BinaryView, BranchType, CoreSymbol, DisassemblyTextLine, FileMetadata, FlowGraph,
    FlowGraphNode, InstructionTextToken, InstructionTextTokenType as TOKENS, LinearDisassemblyLine,
    LinearDisassemblyLineType, RenderLayer, SectionSemantics, Segment, SegmentFlag, Symbol,
    SymbolType, Tag, TagReference, TagType, Type,
    make_views as make_bn_views,
)

RAW_BYTES = bytes(0x80)
EMAIL_BYTES = b"Subject: Example\r\n"


@dataclass
class LegacyLinearDisassemblyLine:
    type: int
    function: object
    block: object
    contents: DisassemblyTextLine


def make_views(blob=RAW_BYTES, *args, **kwargs):
    return make_bn_views(blob, *args, **kwargs)


def make_email_views(segments=()):
    raw = BinaryView("Raw", EMAIL_BYTES, start=0x1000)
    mapped = BinaryView("Mapped", EMAIL_BYTES, segments)
    raw.file = mapped.file = FileMetadata({"Raw": raw, "Mapped": mapped}, "example.eml")
    return raw, mapped


def email_document():
    span = dict(offset=0, length=len(EMAIL_BYTES))
    field = dict(span, kind="header", name="Subject", coverage="decoded")
    root = dict(field, kind="message", name="Message", id=0, parent=None, first_token=0, token_count=1)
    return dict(
        schema=PARSE_TREE, format="email", byte_exact=True,
        file=dict(path="example.eml", size=len(EMAIL_BYTES), sha256=sha256(EMAIL_BYTES).hexdigest()),
        tokens=[dict(field, node=1)],
        cst_nodes=[root, dict(root, **field, id=1, parent=0)],
        coverage=[dict(span, kind="decoded")],
        views=[field],
        morphisms=[dict(span, source="Email", target="HeaderBlock", kind="DecoderParser")],
    )


def email_process_document():
    doc = email_document()
    size = doc["file"]["size"]
    retained = dict(retains_parsed=True, retains_raw_link=False)
    original = dict(retains_parsed=False, retains_raw_link=True)

    def wire(index, obj, offset, length, kind="bytes", retention=None):
        return dict(id=f"w{index}", object=obj, offset=offset, length=length, kind=kind, retention=retention)

    def box(index, op, label, inputs, outputs, offset, length, retention=None):
        return dict(id=f"b{index}", op=op, label=label, kind="DecoderParser", offset=offset, length=length,
                    inputs=[f"w{i}" for i in inputs], outputs=[f"w{i}" for i in outputs], retention=retention)

    doc["process_diagram"] = dict(
        category="Graded Retention DecoderParser", monoidal="SymmetricMonoidal + CopyDelete",
        inputs=["w0"], outputs=["w3", "w5", "w6"],
        wires=[
            wire(0, "Email", 0, size), wire(1, "HeaderWire", 0, 8), wire(2, "BodySlice", 8, size - 8),
            wire(3, "HeaderBlock", 0, 6), wire(4, "MultipartMime", 8, size - 8),
            wire(5, "MimePart 1", 8, 5), wire(6, "TransferDecoded", 13, size - 13, "decoded", retained),
            wire(7, "RawLink", 13, size - 13, "dropped", original), wire(8, "MimePart 2", 13, size - 13),
        ],
        boxes=[
            box(0, "split", "RFC 5322 frame split", [0], [1, 2], 0, size),
            box(1, "morphism", "Read RFC 5322 fields", [1], [3], 0, 6),
            box(2, "morphism", "Read MIME boundary", [2], [4], 8, size - 8),
            box(3, "split", "MIME boundary split", [4], [5, 8], 8, size - 8),
            box(4, "morphism", "base64", [8], [6, 7], 13, size - 13, retained),
            box(5, "discard", "Drop raw link", [7], [], 13, size - 13, retained),
        ],
    )
    return doc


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
                    LinearDisassemblyLine, DisassemblyTextLine, InstructionTextToken, BasicBlock,
                    SectionSemantics, SegmentFlag, SymbolType, Type):
            setattr(mock, cls.__name__, cls)
        mock.InstructionTextTokenType = TOKENS
        mock.RenderLayerDefaultEnableState = SimpleNamespace(DisabledByDefaultRenderLayerDefaultEnableState=0)
        mock.BranchType = BranchType
        mock.LinearDisassemblyLineType = LinearDisassemblyLineType
        mock.BinaryViewType = {}
        mock.Symbol = Symbol
        mock.Settings = lambda: SimpleNamespace(get_string=lambda key, view: "")
        self.warnings = []
        mock.log_warn = self.warnings.append
        self.mock = mock
        patcher = patch.dict(sys.modules, binaryninja=mock)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.annotator = importlib.import_module("silmaril_bn.annotator")
        self.eml = importlib.import_module("silmaril_bn.eml_view")
        self.graphs = importlib.import_module("silmaril_bn.graphs")
        render_layer = importlib.import_module("silmaril_bn.render_layer")
        self.layer = render_layer.SilmarilRenderLayer()
        self.addCleanup(self.annotator.reset_artifact_cache)

    def assertGraphSize(self, graph, nodes, edges):
        self.assertFalse(graph.is_addressable)
        self.assertEqual(len(graph.nodes), nodes)
        self.assertEqual(sum(len(node.outgoing_edges) for node in graph.nodes), edges)

    def test_process_diagram_validation(self):
        doc = email_process_document()
        diagram = normalize(doc).process_diagram
        self.assertEqual(diagram.boxes[0].outputs, ("w1", "w2"))
        self.assertEqual(diagram.wires[6].kind, "decoded")
        for change, error in (
            (lambda d: d["boxes"][1]["inputs"].append("missing"), "Unknown"),
            (lambda d: d["boxes"][3]["inputs"].append("w1"), "multiply consumed"),
            (lambda d: d["boxes"][4]["outputs"].append("w1"), "duplicate producer"),
            (lambda d: d["outputs"].append("w0"), "unconsumed wires"),
            (lambda d: d["boxes"][0]["outputs"].reverse(), "split must partition"),
        ):
            bad = deepcopy(doc)
            change(bad["process_diagram"])
            with self.assertRaisesRegex(ValueError, error):
                normalize(bad)
        bad = deepcopy(doc)
        # Splice a closed loop into a valid process so each cyclic wire still has one consumer.
        cycle = bad["process_diagram"]
        cycle["wires"].append(dict(cycle["wires"][0], id="loop"))
        cycle["boxes"].append(dict(cycle["boxes"][1], id="cycle", inputs=["loop"], outputs=["loop"]))
        with self.assertRaisesRegex(ValueError, "acyclic"):
            normalize(bad)

    def test_email_process_native_flowgraph(self):
        raw, _ = make_email_views()
        doc = email_process_document()
        doc["theorems"] = [dict(decl="Demo.header", kind="parses")]
        self.annotator.annotate_views(raw, doc)
        graph = self.graphs.provenance_graph(self.annotator.loaded_artifact(raw))
        by_title = {node.lines[0].tokens[0].text: node for node in graph.nodes}
        root = by_title["IN │ Email"]
        split = by_title["⊗  RFC 5322 frame split"]
        header = by_title["Read RFC 5322 fields  [DecoderParser]"]
        mime = by_title["Read MIME boundary  [DecoderParser]"]
        multipart = by_title["⊗  MIME boundary split"]
        self.assertEqual(root.outgoing_edges, [(BranchType.UnconditionalBranch, split)])
        self.assertEqual([target for _, target in split.outgoing_edges], [header, mime])
        self.assertEqual(mime.outgoing_edges, [(BranchType.UnconditionalBranch, multipart)])
        transfer = by_title["base64  [DecoderParser]"]
        self.assertIn((BranchType.UnconditionalBranch, transfer), multipart.outgoing_edges)
        self.assertIn((BranchType.FalseBranch, by_title["⏚  Drop raw link"]), transfer.outgoing_edges)
        self.assertIn((BranchType.TrueBranch, by_title["OUT │ TransferDecoded"]), transfer.outgoing_edges)
        provenance = by_title["Lean theorem provenance"]
        self.assertFalse(any(target is provenance for node in graph.nodes for _, target in node.outgoing_edges))
        self.assertTrue(provenance.outgoing_edges)

    def test_legacy_process_uses_span_containment_and_copy(self):
        from silmaril_bn.process import legacy_diagram

        doc = email_document()
        doc["morphisms"] = [
            dict(source=src, target=dst, kind="DecoderParser", offset=offset, length=width,
                 label=dst, retention=retention)
            for src, dst, offset, width, retention in (
                ("Email", "HeaderBlock", 0, 6, None),
                ("Email", "BodySlice", 8, 10, None),
                ("BodySlice", "MimePart", 8, 10, None),
                ("BodySlice", "MimePart", 12, 6, None),
                ("MimePart", "TransferDecoded", 13, 5, {"retains_raw_link": False}),
            )
        ]
        raw, _ = make_email_views()
        artifact = self.annotator.annotate_views(raw, doc)
        self.assertIsNone(artifact.process_diagram)
        diagram = legacy_diagram(artifact)
        self.assertEqual({box.op for box in diagram.boxes}, {"copy", "split", "morphism", "discard"})
        by_wire = {w.id: w for w in diagram.wires}
        transfer = next(box for box in diagram.boxes if box.label == "TransferDecoded")
        self.assertEqual(by_wire[transfer.inputs[0]].span, Span(12, 6))
        graph = self.graphs.provenance_graph(self.annotator.loaded_artifact(raw))
        labels = [node.lines[0].tokens[0].text for node in graph.nodes]
        self.assertIn("Δ  Share source bytes", labels)
        self.assertIn("⊗  Split disjoint spans", labels)
        self.assertIn("⏚  Drop raw link", labels)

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
        self.assertGraphSize(self.graphs.layout_graph(self.annotator.loaded_artifact(raw)), 15, 14)
        report = self.graphs.layout_graph(self.annotator.loaded_artifact(elf))
        self.assertGraphSize(report, 16, 15)
        report_labels = [line.tokens[0].text for node in report.nodes for line in node.lines]
        self.assertIn("View address 0x400010", report_labels)
        self.assertIn("file [0x50, 0x58)", report_labels)
        self.annotator.annotate_views(elf, pages_document())
        # A fresh cache reads the persisted sidecar.
        self.annotator._cache.clear()
        proof_type = elf.get_tag_type("Silmaril Theorem")
        proof_tag = Tag(proof_type, "proof")
        line = DisassemblyTextLine([InstructionTextToken(TOKENS.TextToken, "nop")], 0x400010, tags=[proof_tag])
        linear = LinearDisassemblyLine(LinearDisassemblyLineType.CodeDisassemblyLineType, None, None, line, elf)
        decorated, = self.layer.apply_to_linear_view_object(None, None, None, [linear])
        self.assertEqual(len(line.tokens), 1)
        self.assertEqual(decorated.contents.tags, [proof_tag])
        self.assertIn("raw · .text · 1 theorem(s), axioms Quot.sound", decorated.contents.tokens[-1].text)
        graph = FlowGraph()
        node = FlowGraphNode(graph)
        node.basic_block = BasicBlock(elf)
        node.lines = [line]
        graph.append(node)
        self.layer.apply_to_flow_graph(graph)
        self.assertEqual(node.lines[0].tokens, decorated.contents.tokens)
        self.assertEqual(node.lines[0].address, decorated.contents.address)
        self.assertEqual(decorated._to_core_struct().contents.addr, 0x400010)
        self.assertGraphSize(self.graphs.provenance_graph(self.annotator.loaded_artifact(elf)), 9, 8)
        self.annotator.annotate_views(elf, partition_document())
        self.assertGraphSize(self.graphs.cst_graph(self.annotator.loaded_artifact(elf)), 4, 3)

    def test_wrong_input_and_in_memory_export(self):
        raw, elf = make_views(b"x" + RAW_BYTES[1:], loads=[Segment(0, 0x40, 0x400000, 0x400050)], raw_start=0x1000)
        self.assertEqual(raw.length, len(RAW_BYTES))
        with self.assertRaises(TypeError):
            len(raw)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.annotator.annotate_views(elf, pages_document())
        self.assertEqual(raw.tags, [])
        with export_view(elf) as path:
            self.assertEqual(path.read_bytes(), raw.read(raw.start, raw.length))
        self.assertFalse(path.exists())
        artifact = self.annotator.annotate_views(elf, layout_document())
        mapping = FileMapping(raw, artifact)
        self.assertEqual(mapping.offset_to_address(0x10), 0x1010)
        self.assertEqual(mapping.address_to_offset(0x1010), 0x10)
        self.assertTrue(any(addr == 0x1018 and tag.type.name == "Silmaril Symbol Diff" for addr, tag in raw.tags))

    def test_binaryview_wrapper_identity_and_tag_scope(self):
        raw, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)])
        first, second = elf.file.raw, elf.file.raw
        self.assertIsNot(first, second)
        self.assertEqual(first, second)
        self.assertEqual(hash(first), hash(second))
        self.annotator.annotate_views(elf, layout_document())
        self.assertIs(self.annotator.loaded_artifact(first), self.annotator.loaded_artifact(second))
        tag_type = raw.get_tag_type("Silmaril Decoded")
        auto = Tag(tag_type, "existing auto tag")
        function = Tag(tag_type, "existing function tag")
        raw._tag_refs.extend((TagReference(0, auto, user=False), TagReference(0, function, user=True, data=False)))
        self.assertEqual(raw.get_tags(auto=True), [(0, auto)])
        self.annotator.clear_annotations(second)
        self.assertEqual(raw.get_tags(auto=False), [])
        self.assertEqual(raw.tags_by_type(tag_type), [(0, auto), (0, function)])
        self.assertIsNone(self.annotator.loaded_artifact(first))
        with self.assertRaises(KeyError):
            raw.query_metadata(self.annotator.ARTIFACT)
        self.annotator.clear_annotations(raw)

    def test_email_annotations_on_mapped_and_raw(self):
        for segments in ((), (Segment(0, len(EMAIL_BYTES), 0x4000, 0x4000 + len(EMAIL_BYTES)),)):
            with self.subTest(mapped=bool(segments)):
                raw, mapped = make_email_views(segments)
                doc = email_document()
                artifact = self.annotator.annotate_views(mapped, doc)
                for view in (mapped, raw):
                    self.assertEqual(json.loads(view.query_metadata(self.annotator.ARTIFACT)), doc)
                    self.assertIn(self.annotator.ANNOTATIONS, view.metadata)
                    with patch.object(view, "query_metadata", side_effect=AssertionError("expected cached artifact")):
                        self.assertIs(self.annotator.loaded_artifact(view).artifact, artifact)
                self.assertTrue(any(addr == raw.start for addr, _ in raw.tags))
                if segments:
                    self.assertTrue(any(addr == segments[0].start for addr, _ in mapped.tags))
                else:
                    self.assertEqual(mapped.tags, [])
                    self.assertEqual(json.loads(mapped.query_metadata(self.annotator.ANNOTATIONS)),
                                     dict(tags=[], comments=[], types=[]))

    def test_email_mapped_view_falls_back_to_raw_metadata(self):
        for missing in ("absent", "", None):
            with self.subTest(metadata=missing):
                raw, mapped = make_email_views()
                doc = email_document()
                self.annotator.annotate_views(raw, doc)
                self.assertNotIn(self.annotator.ANNOTATIONS, mapped.metadata)
                self.assertNotIn(self.annotator.ARTIFACT, mapped.metadata)
                if missing != "absent":
                    mapped._metadata[self.annotator.ARTIFACT] = missing
                state = self.annotator.loaded_artifact(mapped)
                self.assertEqual(state.artifact.path, "example.eml")
                self.assertIs(state.mapping.view, mapped)
                self.assertEqual(state.mapping.unmapped, (Span(0, len(EMAIL_BYTES)),))
                doc["file"]["path"] = "updated.eml"
                self.annotator.annotate_views(raw, doc)
                self.assertEqual(self.annotator.loaded_artifact(mapped).artifact.path, "updated.eml")
                self.annotator.clear_annotations(raw)
                self.assertIsNone(self.annotator.loaded_artifact(mapped))

    def test_symbol_mapping_falls_back_for_non_utf8_raw_names(self):
        symbol = CoreSymbol(b"\xff", 0x400010)
        with self.assertRaises(UnicodeDecodeError):
            _ = symbol.raw_name
        _, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)], symbols=[symbol])
        document = layout_document()
        document["symbols"][0]["name"] = "\xff"
        artifact = self.annotator.annotate_views(elf, document)
        diffs = list(self.annotator.symbol_diffs(elf, FileMapping(elf, artifact)))
        self.assertFalse(any("\xff" in diff.text for diff in diffs))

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
        from silmaril_bn.annotate_bndb import main

        raw, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)])
        elf.file.database_contents = b"test database"
        loaded = copy(elf)

        def load(source, update_analysis=True, progress_func=None, options=None):
            self.assertEqual(Path(source).read_bytes(), RAW_BYTES)
            self.assertTrue(update_analysis)
            return loaded

        self.mock.load = load
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(StringIO()):
            binary, sidecar, database = (Path(temp) / n for n in ("file.elf", "sidecar.json", "view.bndb"))
            binary.write_bytes(RAW_BYTES)
            sidecar.write_text(json.dumps(layout_document()))
            self.assertEqual(main([str(binary), "--json", str(sidecar), "--out", str(database)]), 0)
            self.assertEqual(database.read_bytes(), b"test database")
        self.assertTrue(raw.tags and elf.tags)
        self.assertTrue(elf.file.closed)
        with self.assertRaises(ReferenceError):
            hash(loaded)
        self.assertEqual(self.annotator._cache, {})

    def test_headless_reports_native_loader_exception(self):
        from silmaril_bn.annotate_bndb import main

        def load(source):
            raise Exception("Unable to create new BinaryView")

        self.mock.load = load
        with tempfile.TemporaryDirectory() as temp, redirect_stderr(StringIO()) as err:
            sidecar = Path(temp) / "artifact.json"
            sidecar.write_text(json.dumps(layout_document()))
            with self.assertRaises(SystemExit) as exc:
                main(["missing.elf", "--json", str(sidecar), "--out", str(Path(temp) / "out.bndb")])
        self.assertEqual(exc.exception.code, 1)
        self.assertIn("Binary Ninja could not load missing.elf: Unable to create new BinaryView", err.getvalue())

    def test_plugin_entry_registers_commands_setting_and_layer(self):
        commands, settings = [], {}

        class BackgroundTaskThread:
            def __init__(self, initial_progress_text="", can_cancel=False):
                assert isinstance(initial_progress_text, str) and isinstance(can_cancel, bool)

            def start(self):
                self.run()

        class PluginCommand:
            @classmethod
            def register(cls, name, description, action, is_valid=None):
                assert isinstance(name, str) and isinstance(description, str) and callable(action)
                commands.append((name, action))

        class Settings:
            def register_group(self, group, title):
                assert isinstance(group, str) and isinstance(title, str)
                return True

            def register_setting(self, key, properties):
                settings[key] = json.loads(properties)
                return True

            def get_string(self, key, resource=None):
                assert isinstance(resource, BinaryView)
                assert key in settings
                return "/opt/silmaril/silmaril-parse" if key == "silmaril.parserPath" else "/opt/silmaril/elf-staged"

        self.mock.BackgroundTaskThread, self.mock.PluginCommand, self.mock.Settings = BackgroundTaskThread, PluginCommand, Settings
        callbacks = []
        information = []

        def execute_on_main_thread(func):
            assert callable(func)
            callbacks.append(func)

        def get_open_filename_input(prompt, ext=""):
            assert isinstance(prompt, str) and ext == "*.json"
            return str(sidecar)

        def get_choice_input(prompt, title, choices):
            assert isinstance(prompt, str) and title == "Silmaril" and len(choices) == 2
            return 1

        def show_message_box(title, text, buttons=0, icon=0):
            assert title == "Silmaril" and icon == 3
            information.append(text)

        self.mock.execute_on_main_thread = execute_on_main_thread
        self.mock.get_open_filename_input = get_open_filename_input
        self.mock.get_choice_input = get_choice_input
        self.mock.show_message_box = show_message_box
        self.mock.MessageBoxIcon = SimpleNamespace(ErrorIcon=3)
        self.mock.log_error = self.mock.log_info = information.append

        spec = importlib.util.spec_from_file_location("silmaril", PLUGIN / "__init__.py")
        package = importlib.util.module_from_spec(spec)
        with patch.dict(sys.modules, silmaril=package), patch.object(RenderLayer, "registered", []):
            spec.loader.exec_module(package)
            self.assertEqual(RenderLayer.registered, ["Silmaril"])
            self.assertIn("EML", self.mock.BinaryViewType)
            self.assertEqual([name for name, _ in commands], [
                r"Silmaril\Run Silmaril Parser on Current File", r"Silmaril\Load Silmaril JSON Sidecar...",
                r"Silmaril\Show Structure / Proof FlowGraph", r"Silmaril\Clear Silmaril Annotations",
            ])
            run, load, show, clear = [action for _, action in commands]
            gui = sys.modules["silmaril.silmaril_bn.commands"]
            raw, elf = make_views(loads=[Segment(0, 0x40, 0x400000, 0x400050)])
            with tempfile.TemporaryDirectory() as temp:
                sidecar = Path(temp) / "pages.json"
                sidecar.write_text(json.dumps(pages_document()))
                load(elf)
                self.assertEqual(elf.tags, [])
                callbacks.pop()()
                self.assertTrue(elf.tags and raw.tags)
            show(elf)
            self.assertIn("Parser process diagram & provenance", elf.reports[0][0])
            with patch.object(gui, "run_raw", side_effect=ValueError("invalid <ELF> with A & B")) as run_raw:
                run(elf)
                run_raw.assert_called_once_with(raw, "", "/opt/silmaril/silmaril-parse", "/opt/silmaril/elf-staged")
                callbacks.pop()()
            self.assertEqual(information[-1], "<pre>invalid &lt;ELF&gt; with A &amp; B</pre>")
            self.assertFalse(any("Traceback" in message for message in information))
            clear(elf)
            self.assertEqual(elf.tags + raw.tags, [])

            email_raw, mapped = make_email_views()
            with patch.object(gui, "run_raw", return_value=email_document()) as run_raw:
                run(mapped)
                run_raw.assert_called_once_with(
                    email_raw, "example.eml", "/opt/silmaril/silmaril-parse", "/opt/silmaril/elf-staged",
                )
            self.assertIn("running parser on Mapped view", information[-1])
            callbacks.pop()()
            self.assertIn("loaded silmaril.parse-tree.v1 (email)", information[-1])
            self.assertIn("on Mapped, Raw (CST nodes: 2, tokens: 1)", information[-1])
            self.mock.get_choice_input = lambda prompt, title, choices: choices.index("TBytes decomposition tree")
            show(mapped)
            self.assertIn("TBytes decomposition tree", mapped.reports[0][0])
        self.assertEqual(settings["silmaril.elfStagedPath"]["type"], "string")
        self.assertEqual(settings["silmaril.parserPath"]["type"], "string")
        del self.mock.RenderLayer
        messages = []
        self.mock.log_info = messages.append
        commands.clear()
        package = importlib.util.module_from_spec(spec)
        with patch.dict(sys.modules, silmaril=package):
            spec.loader.exec_module(package)
        self.assertEqual(len(commands), 4)
        self.assertIn("require Binary Ninja 5.0 or later", messages[0])

    def test_load_task_reports_unexpected_worker_and_transaction_errors(self):
        class BackgroundTaskThread:
            def __init__(self, *_):
                pass

        callbacks, logs, dialogs = [], [], []
        self.mock.BackgroundTaskThread = BackgroundTaskThread
        self.mock.execute_on_main_thread = callbacks.append
        self.mock.log_error = logs.append
        self.mock.show_message_box = lambda title, text, **_: dialogs.append(text)
        self.mock.MessageBoxIcon = SimpleNamespace(ErrorIcon=3)
        from silmaril_bn.commands import _LoadTask

        raw, mapped = make_email_views()

        def fail_read():
            raise RuntimeError("worker failed")

        _LoadTask(mapped, fail_read).run()
        self.assertEqual(dialogs, [])
        callbacks.pop()()
        self.assertEqual(dialogs, ["<pre>worker failed</pre>"])
        self.assertIn("Traceback (most recent call last)", logs[0])
        self.assertIn("RuntimeError: worker failed", logs[0])

        @contextmanager
        def fail_commit():
            yield
            # Simulate a core transaction discarding both views' pending metadata.
            self.assertIsNotNone(self.annotator.loaded_artifact(mapped))
            for view in (mapped, raw):
                view.remove_metadata(self.annotator.ARTIFACT)
            raise AttributeError("transaction failed")

        with patch.object(mapped, "undoable_transaction", fail_commit):
            _LoadTask(mapped, email_document).run()
            self.assertEqual(len(dialogs), 1)
            callbacks.pop()()
        self.assertEqual(dialogs[-1], "<pre>transaction failed</pre>")
        self.assertIn("Traceback (most recent call last)", logs[-2])
        self.assertIn("AttributeError: transaction failed", logs[-2])
        self.assertIsNone(self.annotator.loaded_artifact(mapped))
        self.assertIsNone(self.annotator.loaded_artifact(raw))

    def test_legacy_partition_with_generic_overlays(self):
        doc = partition_document()
        doc["format"] = "email"
        for row in doc["views"]:
            for key in ("vaddr", "mem_length", "nobits", "meta"):
                row.pop(key)
        artifact = normalize(doc)
        self.assertEqual(artifact.format, "email")
        self.assertEqual(len(artifact.overlays), 3)
        self.assertEqual(artifact.segments + artifact.sections + artifact.symbols, ())

    def raw_email(self, blob, path):
        raw = BinaryView("Raw", blob, start=0x1000)
        raw.file = FileMetadata({"Raw": raw}, str(path))
        return raw

    def test_eml_probe_and_related_views(self):
        valid = b"From: sender@example.org\r\nReceived: first\r\n\tsecond\r\n\r\nText"
        for filename, blob in (("no-extension", valid), ("mail.EML", b"unparsed email"),
                               ("wire", b"Subject: Test\r\n"), ("wire", b"Subject: Test\n\nbody")):
            with self.subTest(filename=filename, blob=blob):
                self.assertTrue(self.eml.EmlView.is_valid_for_data(self.raw_email(blob, filename)))
        magic = (b"\x7fELF", b"MZ", b"\xfe\xed\xfa\xce", b"%PDF", b"PK\x03\x04",
                 b"\x89PNG\r\n\x1a\n", b"GIF89a", b"\x1f\x8b", b"SQLite format 3\x00")
        for wire in (*magic, b""):
            self.assertFalse(self.eml.EmlView.is_valid_for_data(self.raw_email(wire, "binary.eml")))
        for wire in (b"x", b"abc", b"Subject: \x00x\r\n\r\n", b": malformed\r\n\r\n",
                     b"Subject: x\r\nnot a field\r\n\r\n"):
            self.assertFalse(self.eml.EmlView.is_valid_for_data(self.raw_email(wire, "binary")))
        self.assertFalse(self.eml.EmlView.is_valid_for_data(SimpleNamespace()))
        raw = self.raw_email(valid, "sample.eml")
        elf, eml = BinaryView("ELF", valid), self.eml.EmlView(raw)
        elf.file = raw.file
        raw.file._views.update(ELF=elf, EML=eml)
        self.assertEqual([v.view_type for v in related_views(raw)], ["Raw", "ELF", "EML"])
        self.assertEqual([v.view_type for v in related_views(elf)], ["ELF", "Raw", "EML"])
        self.assertEqual([v.view_type for v in related_views(eml)], ["EML", "Raw", "ELF"])

    def test_eml_init_fallback(self):
        blob = b"malformed data"
        for failure in (FileNotFoundError("missing parser"), ValueError("rejected input")):
            with self.subTest(failure=failure), patch.object(self.eml, "run_view", side_effect=failure):
                raw = self.raw_email(blob, "message.eml")
                active = self.eml.EmlView(raw)
                self.assertTrue(active.init())
                self.assertTrue(active.init())
                self.assertEqual(active.segments, [Segment(0, len(blob), 0, len(blob))])
                self.assertEqual(active.segment_flags, [SegmentFlag.SegmentReadable])
                self.assertFalse(active.sections or active.data_vars or active.auto_symbols or active.tags)
                self.assertIn(str(failure), self.warnings[-1])
        with tempfile.TemporaryDirectory() as temp, patch.object(self.eml, "run_view") as parser:
            path = Path(temp) / "message.eml"
            Path(f"{path}.silmaril.json").write_text("{invalid", encoding="utf-8")
            active = self.eml.EmlView(self.raw_email(blob, path))
            self.assertTrue(active.init())
            self.assertEqual(len(active.segments), 1)
            self.assertFalse(active.tags)
            parser.assert_not_called()

    def test_eml_disambiguates_received_and_rejects_stale_sidecar(self):
        executable = ROOT / ".lake/build/bin/silmaril-parse"
        if not executable.is_file():
            self.skipTest("build silmaril-parse to run the native integration test")
        wire = b"Received: first\r\nReceived: second\r\nSubject: example\r\n\r\nPayload"
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "message.eml"
            path.write_bytes(wire)
            parsed = run_parser(path, executable)
            sidecar = Path(f"{path}.silmaril.json")
            sidecar.write_text(json.dumps(parsed), encoding="utf-8")
            raw = self.raw_email(wire, path)
            self.annotator.annotate_views(raw, parsed)
            active = self.eml.EmlView(raw)
            raw.file._views["EML"] = active
            self.assertEqual(self.annotator.loaded_artifact(active).raw_source, raw)
            with patch.object(active, "define_auto_data_var", None):
                self.assertTrue(active.init())
            names = {symbol.raw_name for symbol in active.auto_symbols}
            self.assertTrue({"hdr_received", "hdr_received_2"} <= names)
            before = active.tags
            self.eml.install_document(active, parsed)
            self.assertEqual(before, active.tags)
            stale = self.eml.EmlView(self.raw_email(wire.replace(b"Payload", b"Changed"), path))
            self.assertTrue(stale.init())
            self.assertFalse(stale.sections or stale.data_vars or stale.tags)
            self.assertIn("SHA-256", self.warnings[-1])

            sidecar.unlink()
            raw = self.raw_email(wire, path)
            delayed = self.eml.EmlView(raw)
            raw.file._views["EML"] = delayed
            with patch.object(self.eml, "run_view", side_effect=FileNotFoundError("missing parser")):
                self.assertTrue(delayed.init())
            self.assertFalse(delayed.data_vars)
            self.eml.install_document(delayed, parsed)
            self.assertTrue(delayed.data_vars and delayed.tags)

    def assert_email_native_view(self, view, artifact):
        self.assertEqual(view.segments, [Segment(0, artifact.size, 0, artifact.size)])
        self.assertEqual(view.segment_flags, [SegmentFlag.SegmentReadable])
        self.assertTrue(any(name.startswith("header_block") for name in view.sections))
        self.assertTrue(any(name.startswith("header_body_separator") for name in view.sections))
        self.assertTrue(any(name.startswith("body_") for name in view.sections))
        self.assertEqual({a: t.width for a, t in view.data_vars.items()},
                         {t.span.offset: t.span.length for t in artifact.tokens})
        self.assertTrue(any(t.element.kind == "char" for t in view.data_vars.values()))
        names = {symbol.raw_name for symbol in view.auto_symbols}
        self.assertTrue({"eml_message", "eml_body", "hdr_subject"} <= names)
        self.assertEqual(len(names), len(view.auto_symbols))
        for s in artifact.overlays:
            if s.kind in {"mime_part", "attachment", "transfer_payload"}:
                self.assertTrue(any(name.startswith(s.kind) and (off, n) == (s.span.offset, s.span.length)
                                    for name, (off, n, _) in view.sections.items()))
            if s.kind == "attachment":
                self.assertTrue(any(kind == SectionSemantics.ReadWriteDataSectionSemantics
                                    and (off, n) == (s.span.offset, s.span.length)
                                    for off, n, kind in view.sections.values()))
                self.assertTrue(any(s.span.offset <= off < s.span.end and t.element.kind == "uint"
                                    for off, t in view.data_vars.items()))
        state = self.annotator.loaded_artifact(view)
        self.assertEqual(state.mapping.offset_to_address(0), 0)
        self.assertEqual(state.mapping.address_to_offset(artifact.size - 1), artifact.size - 1)
        self.assertIn("decode_lossless", view.get_comment_at(0))

    def test_native_parse_tree_in_both_views(self):
        from silmaril_bn.annotate_bndb import main

        executable = ROOT / ".lake/build/bin/silmaril-parse"
        if not executable.is_file():
            self.skipTest("build silmaril-parse to run the native integration test")
        elf_fixture = ROOT / "examples/dyn/pinned/hello-gcc"
        emails = tuple(sorted((PLUGIN / "fixtures").glob("*.eml")))
        self.assertEqual(len(emails), 5)
        for fixture in (elf_fixture, *emails):
            email = fixture in emails
            with self.subTest(input=fixture.name), tempfile.TemporaryDirectory() as temp:
                blob = fixture.read_bytes()
                doc = run_parser(fixture, executable)
                artifact = normalize(doc)
                self.assertEqual(artifact.schema, PARSE_TREE)
                self.assertEqual(artifact.format, "email" if email else "elf")
                self.assertEqual(artifact.sha256, sha256(blob).hexdigest())
                self.assertTrue(artifact.byte_exact)
                diagram = artifact.process_diagram
                self.assertIsNotNone(diagram)
                wires = {w.id: w for w in diagram.wires}
                self.assertTrue(artifact.overlays and artifact.morphisms and artifact.theorems)
                for theorem in artifact.theorems:
                    declaration = (ROOT / theorem.file).read_text().splitlines()[theorem.line - 1]
                    self.assertIn(theorem.decl.split(".")[-1], declaration)
                    self.assertIn("theorem ", declaration)
                    self.assertTrue(theorem.statement and theorem.windows and theorem.kernel_only)
                    self.assertEqual(theorem.status, "proved")
                    self.assertLessEqual(set(theorem.axioms), {"propext", "Classical.choice", "Quot.sound"})
                for partition in (artifact.tokens, artifact.coverage):
                    cursor = 0
                    for row in partition:
                        self.assertEqual(row.span.offset, cursor)
                        self.assertGreater(row.span.length, 0)
                        cursor = row.span.end
                    self.assertEqual(cursor, len(blob))
                if email:
                    self.assertEqual(diagram.category, "Graded Retention DecoderParser")
                    self.assertEqual(artifact.sections + artifact.segments, ())
                    transfers = [edge for edge in artifact.morphisms if edge.target == "TransferDecoded"]
                    discards = [box for box in diagram.boxes if box.op == "discard"]
                    self.assertEqual(len(discards), len(transfers))
                    for edge in transfers:
                        self.assertEqual(edge.retention, {"retains_raw_link": False, "retains_parsed": True})
                    for box in discards:
                        self.assertEqual(wires[box.inputs[0]].object, "RawLink")
                    self.assertEqual(run_parser(fixture, executable, format="email"), doc)
                    copied = Path(temp) / fixture.name
                    copied.write_bytes(blob)
                    raw = self.raw_email(blob, copied)
                    active = self.eml.EmlView(raw)
                    raw.file._views["EML"] = active
                    self.assertEqual(run_view(raw, str(executable)),
                                     dict(doc, file=dict(doc["file"], path=str(copied))))
                    if fixture.name == "sample.eml":
                        self.assertEqual(len(transfers), 1)
                        self.assertEqual(len(discards), 1)
                        Path(f"{copied}.silmaril.json").write_text(json.dumps(doc), encoding="utf-8")
                        with patch.object(self.eml, "run_view") as parser:
                            self.assertTrue(active.init())
                            parser.assert_not_called()
                    else:
                        with patch.object(self.mock, "Settings", lambda: SimpleNamespace(
                                get_string=lambda key, view: str(executable))):
                            self.assertTrue(active.init())
                    self.assertEqual(self.warnings, [])
                    sections = active.sections.copy()
                    tags = list(active.tags)
                    self.assertTrue(active.init())
                    self.assertEqual((active.sections, active.tags), (sections, tags))
                    self.assert_email_native_view(active, artifact)
                    if fixture.name == "plain.eml":
                        self.assertTrue(artifact.header["plain_verified"])
                        self.assertTrue(any(t.decl.endswith("Eml.Plain.parse_sound") for t in artifact.theorems))
                    if fixture.name == "rfc6532_utf8.eml":
                        self.assertEqual(artifact.header["subject"].strip(), "Réunion — 東京")
                    if fixture.name in {"multipart_mixed.eml", "nested_multipart.eml", "sample.eml"}:
                        boundary_nodes = [node for node in artifact.cst_nodes if node.kind == "boundary"]
                        self.assertTrue(boundary_nodes)
                        self.assertTrue({"header_block", "header_body_separator", "mime_part"} <=
                                        {n.kind for n in artifact.cst_nodes})
                        self.assertTrue(any(box.op == "split" and box.label == "MIME boundary split"
                                            for box in diagram.boxes))
                        for node in boundary_nodes:
                            wire = blob[node.span.offset:node.span.end]
                            self.assertRegex(wire, rb"^(?:\r\n)?--[^\r\n]+(?:\r\n)?$")
                        self.assertTrue({"preamble", "epilogue"} <= {n.kind for n in artifact.cst_nodes})
                    if fixture.name == "multipart_mixed.eml":
                        self.assertEqual({v.meta["encoding"].lower().strip() for v in artifact.overlays
                                          if v.kind == "transfer_payload"}, {"base64", "quoted-printable"})
                    if fixture.name == "nested_multipart.eml":
                        self.assertEqual(sum(e.target == "MultipartMime" for e in artifact.morphisms), 2)
                        self.assertTrue(any(e.label == "message/rfc822" for e in artifact.morphisms))
                        embedded, = [box for box in diagram.boxes if box.label == "message/rfc822"]
                        self.assertEqual(wires[embedded.outputs[0]].object, "Email")
                        self.assertTrue(any(box.inputs == embedded.outputs for box in diagram.boxes))
                else:
                    loads = [Segment(s.span.offset, s.span.length, s.vaddr, s.vaddr + s.memsz)
                             for s in artifact.segments if s.kind == 1]
                    raw, active = make_views(blob, loads)
                    self.assertTrue(artifact.sections and artifact.symbols)
                    self.assertEqual(diagram.category, "DecoderParser")
                    self.assertEqual(diagram.boxes[0].op, "copy")
                    resolvers = [b for b in diagram.boxes if len(b.inputs) == 2]
                    self.assertEqual(len(resolvers), 2)
                    for box in resolvers:
                        self.assertEqual([wires[w].object for w in box.inputs],
                                         ["SymbolTableSlice", "StringTableSlice"])
                        self.assertEqual([wires[w].object for w in box.outputs], ["SymbolTable"])
                self.annotator.annotate_views(active, doc)
                for view in (raw, active):
                    state = self.annotator.loaded_artifact(view)
                    tag_types = {tag.type.name for _, tag in view.tags}
                    expected_tags = {"Silmaril Theorem"}
                    if email or view.view_type == "Raw":
                        expected_tags.update(("Silmaril Token", "Silmaril CST", "Silmaril Morphism"))
                    self.assertTrue(expected_tags <= tag_types, tag_types)
                    for graph in (self.graphs.cst_graph, self.graphs.layout_graph):
                        self.assertTrue(graph(state).nodes)
                    provenance = self.graphs.provenance_graph(state)
                    titles = {node.lines[0].tokens[0].text for node in provenance.nodes}
                    self.assertTrue(any(title.startswith("IN │ ") for title in titles))
                    self.assertTrue({theorem.decl for theorem in artifact.theorems} <= titles)
                    address = view.start if email or view.view_type == "Raw" else loads[0].start
                    line = DisassemblyTextLine([InstructionTextToken(TOKENS.TextToken, "data")], address)
                    linear = LinearDisassemblyLine(LinearDisassemblyLineType.DataVariableLineType,
                                                   None, None, line, view)
                    rendered, = self.layer.apply_to_linear_view_object(None, None, None, [linear])
                    self.assertIn("Silmaril", rendered.contents.tokens[-1].text)

                if not email:
                    with patch.object(self.graphs, "REPORT_LIMIT", 24):
                        reduced = self.graphs.provenance_graph(self.annotator.loaded_artifact(raw))
                    labels = {node: node.lines[0].tokens[0].text for node in reduced.nodes}
                    self.assertTrue(any("more section lanes" in title for title in labels.values()))
                    self.assertTrue(any(title.startswith("Read ELF64 header") for title in labels.values()))
                    for node in (n for n, title in labels.items() if title.startswith("Resolve symbols")):
                        upstream = [parent for parent in reduced.nodes
                                    for _, target in parent.outgoing_edges if target is node]
                        self.assertEqual(len(upstream), 2)
                    self.assertEqual(sum(title.startswith("Resolve symbols") for title in labels.values()), 2)

                if email:
                    self.assertFalse(any(".text" in tag.data for _, tag in raw.tags))
                self.annotator.reset_artifact_cache()
                if not email:
                    raw.file.database_contents = b"mock ELF database"
                    self.mock.load = lambda path: copy(active)
                sidecar, db = Path(temp) / "artifact.json", Path(temp) / "export.bndb"
                sidecar.write_text(json.dumps(doc), encoding="utf-8")
                with redirect_stdout(StringIO()):
                    self.assertEqual(main([str(fixture), "--json", str(sidecar), "--out", str(db)]), 0)
                self.assertEqual(db.read_bytes(), b"mock EML database" if email else b"mock ELF database")
                if fixture.name == "sample.eml":
                    native_db = Path(temp) / "native.bndb"
                    with redirect_stdout(StringIO()):
                        self.assertEqual(main([str(fixture), "--parser", str(executable),
                                               "--out", str(native_db)]), 0)
                    self.assertEqual(native_db.read_bytes(), b"mock EML database")

                doc["tokens"][0]["length"] += 1
                with self.assertRaisesRegex(ValueError, "partition"):
                    normalize(doc)

    def test_native_nested_multipart(self):
        executable = ROOT / ".lake/build/bin/silmaril-parse"
        if not executable.is_file():
            self.skipTest("build silmaril-parse to run the native integration test")
        source = (PLUGIN / "fixtures/sample.eml").read_bytes()
        original = b"Content-Type: text/plain; charset=utf-8\r\n\r\n"
        replacement = (b"Content-Type: multipart/alternative; boundary=inner\r\n\r\n"
                       b"--inner\r\n" + original + b"First version\r\n--inner\r\n" + original)
        nested = source.replace(original, replacement, 1).replace(
            b"\r\nHere are the notes we discussed.\r\n",
            b"\r\nHere are the notes we discussed.\r\n--inner--\r\n", 1)
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "without-extension"
            path.write_bytes(nested)
            tree = normalize(run_parser(path, executable))
        self.assertEqual(sum(n.kind == "multipart_mime" for n in tree.cst_nodes), 2)
        self.assertEqual(sum(e.target == "MultipartMime" for e in tree.morphisms), 2)
        self.assertEqual(sum(b.label == "MIME boundary split" for b in tree.process_diagram.boxes), 2)
        self.assertEqual(tree.sha256, sha256(nested).hexdigest())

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
        line = LinearDisassemblyLine(LinearDisassemblyLineType.DataVariableLineType, None, None, raw_text, raw)
        rendered, = self.layer.apply_to_linear_view_object(None, None, None, [line])
        self.assertIn(".symtab", rendered.contents.tokens[-1].text)
        expected = 6 + len(artifact.segments) + len(artifact.sections) + len(artifact.regions)
        expected += len({c.kind for c in artifact.coverage})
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
