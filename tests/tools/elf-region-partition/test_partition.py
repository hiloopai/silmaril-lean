#!/usr/bin/env python3
"""Regression checks for tools/elf-region-partition on the tiny deterministic fixture.

Run with `python3 -I -W error tests/tools/elf-region-partition/test_partition.py`.
Set SQLITE_ELF to the pinned SQLite shared object from tools/hdd-sqlite/build.sh
to also partition and validate it (not run in CI).
"""

import copy
import hashlib
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
TOOL = REPO / "tools" / "elf-region-partition"
sys.path.insert(0, str(TOOL))
import fixture  # noqa: E402
import partition  # noqa: E402
import propose  # noqa: E402
import render_lean  # noqa: E402
import transport_sqlite  # noqa: E402
import validate  # noqa: E402

FIXTURE_SHA256 = "edebd30fbe484a84dfe1fdc698b602f3756e24917561c3ea6898ba5ef448ddb1"
SHIFTED_SHA256 = "1224e62016b203d875c2a9f045407d9dc35c08a9e0f5b3fdf5fe2568cc23ea2b"
SQLITE_SHA256 = "1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660"


def proposals_file(tmp, data):
    path = Path(tmp, f"proposals-{len(os.listdir(tmp))}.json")
    path.write_text(json.dumps(data))
    return path


class Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.blob = fixture.build()
        cls.elf = Path(cls.tmp.name, "fixture.elf")
        cls.elf.write_bytes(cls.blob)
        funcs = proposals_file(cls.tmp.name, propose.propose("functions", cls.elf, "objdump"))
        cls.m = partition.manifest(cls.blob, "fixture", [funcs], 64)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def verdicts(self, m, blob=None):
        return {k: v["ok"] for k, v in validate.validate(m, blob or self.blob).items()}

    def test_fixture_is_pinned_and_deterministic(self):
        self.assertEqual(hashlib.sha256(self.blob).hexdigest(), FIXTURE_SHA256)
        self.assertEqual(fixture.build(), self.blob)
        self.assertEqual(hashlib.sha256(fixture.build(shift=True)).hexdigest(), SHIFTED_SHA256)

    def test_manifest_is_deterministic(self):
        funcs = proposals_file(self.tmp.name, propose.propose("functions", self.elf, "objdump"))
        again = partition.manifest(self.blob, "fixture", [funcs], 64)
        self.assertEqual(partition.dump(again), partition.dump(self.m))

    def test_all_checks_pass(self):
        self.assertEqual(self.verdicts(self.m), dict.fromkeys(
            ("coverage", "byte_fidelity", "shape", "elf_tables"), True))

    def test_hierarchy(self):
        by_name = {n["name"]: n for n in self.m["cst_nodes"]}
        kinds = {t["kind"] for t in self.m["tokens"]}
        self.assertTrue({"padding", "gap", "function", "chunk", "section",
                         "elf_header", "program_header", "section_header"} <= kinds)
        # The PT_NOTE segment aliases the note section, which sits inside the first load.
        note = [v for v in self.m["views"] if v["name"] == "phdr2:PT_NOTE"][0]
        self.assertEqual((note["relation"], note["node"]),
                         ("same_span", by_name[".note.fixture"]["id"]))
        # NOBITS and file-less segments keep their memory extent and claim no bytes.
        bss = [v for v in self.m["views"] if v["name"] == ".bss"][0]
        self.assertEqual((bss["nobits"], bss["file_length"], bss["mem_length"]), (True, 0, 16))
        load1 = [v for v in self.m["views"] if v["name"] == "phdr1:PT_LOAD"][0]
        self.assertEqual((load1["file_length"], load1["mem_length"]), (8, 24))
        self.assertNotEqual(load1["vaddr"], load1["file_offset"])
        # Alias symbols share one extent, which becomes one function branch in `.text`.
        self.assertEqual([(n["kind"], n["name"]) for n in self.m["cst_nodes"]
                          if n["parent"] == by_name[".text"]["id"]],
                         [("function", "_start|entry"), ("gap", "gap@+0x9"),
                          ("function", "helper")])
        entry = [v for v in self.m["views"] if v["name"] == "entry"][0]
        self.assertEqual(self.m["views"][entry["alias_of"]]["name"], "_start")
        # The nonzero bytes no header claims stay as an explicit gap token.
        gap = [t for t in self.m["tokens"] if t["kind"] == "gap"
               and self.m["cst_nodes"][t["node"]]["parent"] == 0][0]
        self.assertEqual(self.blob[gap["offset"]:gap["offset"] + 4], b"\xde\xad\xbe\xef")
        # Budget 64 splits the 96-byte symbol table and nothing at or below 64 bytes.
        self.assertEqual(max(t["length"] for t in self.m["tokens"]), 64)
        self.assertEqual([c["length"] for c in self.m["cst_nodes"]
                          if c["parent"] == by_name[".symtab"]["id"]], [64, 32])

    def test_proposals_never_overclaim(self):
        plt = [n for n in self.m["cst_nodes"] if n["name"] == ".plt"][0]
        text = [n for n in self.m["cst_nodes"] if n["name"] == ".text"][0]
        sha = self.m["input"]["sha256"]
        hostile = proposals_file(self.tmp.name, {
            "schema": partition.PROPOSAL_SCHEMA, "input_sha256": sha, "source": "hostile",
            "cuts": [{"offset": 10, "kind": "section", "name": "fake-in-header"},
                     {"offset": plt["offset"] + 16, "kind": "block"},
                     {"offset": text["offset"] + text["length"], "kind": "insn"}],
            "extents": [{"offset": plt["offset"] + 8, "length": 40, "name": "straddle"}]})
        m = partition.manifest(self.blob, "fixture", [hostile], 0)
        self.assertEqual(m["producer"]["refused_cuts"], {
            "extent_not_in_one_section": 1, "extent_is_whole_section": 0,
            "extent_overlaps_extent": 0, "outside_section": 1, "on_existing_boundary": 1})
        kids = [n for n in m["cst_nodes"] if n["parent"] == plt["id"]]
        self.assertEqual([(k["kind"], k["provenance"]) for k in kids],
                         [("unlabeled", "fill"), ("block", "heuristic:hostile")])
        self.assertEqual([n["name"] for n in m["cst_nodes"] if n["id"] == plt["id"]], [".plt"])
        ext = [v for v in m["views"] if v["view"] == "proposal_extent"][0]
        self.assertEqual((ext["relation"], ext["meta"]["aligned"]), ("within", False))
        # The validator would reject a heuristic node that claims a structural kind.
        self.assertTrue(all(self.verdicts(m).values()))
        bad = copy.deepcopy(m)
        [n for n in bad["cst_nodes"] if n["provenance"] == "heuristic:hostile"][0]["kind"] = "section"
        self.assertFalse(self.verdicts(bad)["shape"])
        with self.assertRaises(SystemExit):
            other = proposals_file(self.tmp.name, {"schema": partition.PROPOSAL_SCHEMA,
                                                   "input_sha256": "0" * 64, "source": "x",
                                                   "cuts": []})
            partition.manifest(self.blob, "fixture", [other], 0)

    def test_negative_manifests(self):
        def broken(edit):
            m = copy.deepcopy(self.m)
            edit(m)
            return self.verdicts(m)

        def drop_token(m):
            del m["tokens"][3]
        self.assertFalse(broken(drop_token)["coverage"])

        def overlap(m):
            m["tokens"][4]["offset"] -= 1
            m["tokens"][4]["length"] += 1
        v = broken(overlap)
        self.assertFalse(v["coverage"])
        self.assertTrue(v["byte_fidelity"] is False or v["shape"] is False)

        def zero(m):
            m["tokens"][2]["length"] = 0
        self.assertFalse(broken(zero)["coverage"])

        def reorder(m):
            kids = [n for n in m["cst_nodes"] if n["parent"] == 0]
            kids[0]["order"], kids[1]["order"] = kids[1]["order"], kids[0]["order"]
        self.assertFalse(broken(reorder)["shape"])

        def rel(m):
            m["cst_nodes"][5]["rel_offset"] += 1
        self.assertFalse(broken(rel)["shape"])

        def meta(m):
            m["cst_nodes"][1]["meta"] = {"x": "y" * 2000}
        self.assertFalse(broken(meta)["shape"])

        def nobits(m):
            [v for v in m["views"] if v["nobits"]][0]["file_length"] = 4
        self.assertFalse(broken(nobits)["shape"])

        def section_view(m):
            [v for v in m["views"] if v["name"] == ".text"][0]["file_offset"] += 1
        self.assertFalse(broken(section_view)["elf_tables"])

        def header_kind(m):
            [n for n in m["cst_nodes"] if n["name"] == "phdr1"][0]["kind"] = "padding"
            [t for t in m["tokens"] if t["name"] == "phdr1"][0]["kind"] = "padding"
        v = broken(header_kind)
        self.assertEqual((v["shape"], v["elf_tables"]), (True, False))

        def missing(m):
            del m["cst_nodes"][3]["rel_offset"]
        self.assertFalse(broken(missing)["shape"])

        flipped = bytearray(self.blob)
        flipped[400] ^= 1
        v = self.verdicts(self.m, bytes(flipped))
        self.assertEqual((v["coverage"], v["byte_fidelity"], v["shape"]), (True, False, True))

    def test_sqlite_transport(self):
        db = Path(self.tmp.name, "m.db")
        transport_sqlite.to_sqlite(self.m, str(db))
        back = transport_sqlite.to_json(str(db))
        self.assertEqual(transport_sqlite.canon(back), transport_sqlite.canon(self.m))
        con = sqlite3.connect(db)
        self.assertEqual(con.execute("SELECT count(*) FROM tokens").fetchone()[0],
                         len(self.m["tokens"]))
        # The SQL table alone recovers coverage: lengths sum to the file length.
        self.assertEqual(con.execute("SELECT sum(length) FROM tokens").fetchone()[0], len(self.blob))
        with self.assertRaises(sqlite3.IntegrityError):
            con.execute("INSERT INTO tokens VALUES (999, 0, 0, 'gap', 'z', 0, NULL)")
        with self.assertRaises(sqlite3.IntegrityError):
            con.execute("UPDATE cst_nodes SET meta = ? WHERE id = 0",
                        (json.dumps({"x": "y" * 2000}),))
        con.close()

    def test_json_sample_is_current(self):
        sample = Path(__file__).with_name("fixture.manifest.json")
        self.assertEqual(json.loads(sample.read_text()), render_lean.manifest_of(self.blob, "fixture"))
        self.assertEqual(render_lean.manifest_of(self.blob, "fixture"), self.m)

    def test_lean_fixture_is_current(self):
        for rel, text in render_lean.render().items():
            self.assertEqual((REPO / rel).read_text(), text, rel)

    def test_readelf_agrees(self):
        try:
            out = subprocess.run(["readelf", "-SW", str(self.elf)], check=True,
                                 capture_output=True, text=True, env={"LC_ALL": "C"}).stdout
        except FileNotFoundError:
            self.skipTest("readelf not installed")
        for v in self.m["views"]:
            if v["view"] == "section" and v["file_length"]:
                self.assertRegex(out, rf"\] {v['name']}\s+\w+\s+0*{v['vaddr']:x} "
                                      rf"0*{v['file_offset']:x} 0*{v['file_length']:x} ")


@unittest.skipUnless(os.environ.get("SQLITE_ELF"), "SQLITE_ELF is not set")
class PinnedSqlite(unittest.TestCase):
    def test_regions(self):
        path = Path(os.environ["SQLITE_ELF"])
        blob = path.read_bytes()
        self.assertEqual(hashlib.sha256(blob).hexdigest(), SQLITE_SHA256)
        m = partition.manifest(blob, path.name, [], 4096)
        report = validate.validate(m, blob)
        self.assertTrue(all(v["ok"] for v in report.values()), report)
        self.assertEqual(max(t["length"] for t in m["tokens"]), 4096)
        names = {n["name"] for n in m["cst_nodes"] if n["kind"] == "section"}
        self.assertTrue({".plt", ".plt.got", ".text", ".rodata", ".data"} <= names)


if __name__ == "__main__":
    unittest.main()
