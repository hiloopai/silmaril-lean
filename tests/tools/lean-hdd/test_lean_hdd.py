#!/usr/bin/env python3
"""Synthetic generator, verifier, and optional Lean kernel regressions."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest

TOOLS = Path(__file__).resolve().parents[3] / "tools" / "lean-hdd"
sys.path.insert(0, str(TOOLS))

from blake3 import blake3  # noqa: E402
from lean_hdd import Options, generate, manifest_options, verify  # noqa: E402

KERNEL = "--kernel" in sys.argv
if KERNEL:
    sys.argv.remove("--kernel")


def registry(store: Path):
    with (store / "Registry.jsonl").open() as file:
        for line in file:
            yield json.loads(line)


def metadata(path: Path):
    with path.open("rb") as file:
        return tomllib.load(file)


class LeanHddTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)

    def store(self, name: str, data: bytes, *, page_size: int = 4, leaf_bytes: int = 8,
              fanout: int = 2, layout: str = "auto") -> tuple[Path, Path]:
        source = self.directory / (name + ".bin")
        output = self.directory / name
        source.write_bytes(data)
        options = Options(name, page_size, leaf_bytes, fanout, layout, "test-fixture", {"suite": "synthetic"})
        generate(source, output, options)
        verify(source, output)
        return source, output

    def test_tiny_dense_and_portable(self):
        source, output = self.store("Tiny", b"\xff\x01\0\xac\x06\x07\0")
        root = metadata(output / "Store.toml")
        self.assertEqual(root["layout"]["mode"], "tiny")
        self.assertEqual(root["zero_tail"], {"start_byte": 7, "end_byte": 8})
        self.assertEqual((root["exact_byte_size"], root["nonzero_page_count"], root["nonzero_byte_count"]),
                         (7, 2, 5))
        leaf = metadata(output / root["ranges"][0]["metadata_path"])
        self.assertEqual(leaf["ranges"][1]["end_byte"], 7)
        leaf_source = (output / leaf["source_path"]).read_text()
        self.assertIn("def page_00000000 : Nat := 0xac0001ff", leaf_source)
        self.assertIn("def page_00000001 : Nat := 0x706", leaf_source)
        self.assertNotIn("0xac0001ff", (output / root["source_path"]).read_text())
        renamed = source.with_name("copied.bin")
        source.rename(renamed)
        verify(renamed, output)

    def test_hierarchical_sparse_geometry(self):
        for page_size in (512, 1024, 4096):
            with self.subTest(page_size=page_size):
                leaf_bytes = 4096
                end = 6 * leaf_bytes + page_size // 2
                data = bytearray(end)
                for offset in (leaf_bytes - 1, leaf_bytes, 6 * leaf_bytes):
                    data[offset] = 5
                _, store = self.store(f"Sparse{page_size}", bytes(data),
                                      page_size=page_size, leaf_bytes=leaf_bytes, fanout=3)
                root = metadata(store / "Store.toml")
                self.assertEqual(root["exact_byte_size"], end)
                self.assertEqual(root["blake3"], blake3(data).hexdigest())
                self.assertEqual(root["layout"]["mode"], "hierarchical")
                self.assertEqual(root["layout"]["effective_fanout"], 2)
                self.assertEqual(root["nonzero_page_count"], 3)
                leaves = [row for row in registry(store) if row["kind"] == "leaf_blob"]
                self.assertEqual([row["module"].rsplit(".", 1)[-1] for row in leaves],
                                 ["Leaf_00000000", "Leaf_00000001", "Leaf_00000006"])
                for entry in registry(store):
                    node = metadata(store / entry["metadata_path"])
                    ranges = node["ranges"]
                    self.assertEqual(ranges[0]["start_byte"], entry["start_byte"])
                    self.assertEqual(ranges[-1]["end_byte"], entry["end_byte"])
                    self.assertTrue(all(left["end_page"] == right["start_page"]
                                        for left, right in zip(ranges, ranges[1:])))
                    if entry["kind"] != "leaf_blob":
                        self.assertLessEqual(sum(row["kind"] != "zero" for row in ranges), 2)
                self.assertLessEqual(len((store / root["source_path"]).read_bytes()), 4096)

    def test_empty_and_zero_hierarchical(self):
        _, empty = self.store("Empty", b"")
        self.assertEqual([row["kind"] for row in registry(empty)], ["leaf_blob", "root"])
        empty_metadata = metadata(empty / "Store.toml")
        leaf = metadata(empty / empty_metadata["ranges"][0]["metadata_path"])
        self.assertEqual(leaf["ranges"], [])
        self.assertEqual(leaf["blake3"], "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")
        _, zeros = self.store("Zeros", bytes(25))
        root = metadata(zeros / "Store.toml")
        self.assertEqual([row["kind"] for row in registry(zeros)], ["root"])
        self.assertEqual(root["ranges"], [{"kind": "zero", "start_page": 0, "end_page": 7,
                                          "start_byte": 0, "end_byte": 25}])
        self.assertEqual(root["zero_tail"], {"start_byte": 25, "end_byte": 28})

    def test_same_length_mutations_and_inventory(self):
        original = b"original bytes"
        changed = b"mutated bytes!"
        source, output = self.store("Mutation", original)
        self.assertEqual(len(original), len(changed))
        source.write_bytes(changed)
        with self.assertRaisesRegex(ValueError, "output bytes differ"):
            verify(source, output)

        # Matching metadata and registry still leave the stale Lean payload.
        regenerated = self.directory / "Regenerated"
        generate(source, regenerated, manifest_options(output))
        originals = {}
        for expected in regenerated.rglob("*.toml"):
            observed = output / expected.relative_to(regenerated)
            originals[observed] = observed.read_bytes()
            observed.write_bytes(expected.read_bytes())
        with self.assertRaisesRegex(ValueError, r"output bytes differ: .*\.lean"):
            verify(source, output)

        source.write_bytes(original)
        for observed, contents in originals.items():
            observed.write_bytes(contents)
        index = output / "Registry.jsonl"
        index_bytes = index.read_bytes()
        index.write_bytes(index_bytes.replace(b'"root"', b'"ROOT"'))
        self.assertEqual(len(index.read_bytes()), len(index_bytes))
        with self.assertRaisesRegex(ValueError, "Registry.jsonl"):
            verify(source, output)
        index.write_bytes(index_bytes)
        (output / "extra.lean").touch()
        with self.assertRaisesRegex(ValueError, "unexpected output path"):
            verify(source, output)

    def test_rejects_geometry_outside_core_profile(self):
        source = self.directory / "sample.bin"
        source.write_bytes(b"abcd")
        output = self.directory / "Invalid"
        for page_size, leaf_bytes in ((3, 6), (4, 12)):
            options = Options("Invalid", page_size, leaf_bytes, 2, "auto", "sample", {})
            with self.assertRaisesRegex(ValueError, "powers of two"):
                generate(source, output, options)
            self.assertFalse(output.exists())

    def lean(self, store: Path, path: str, caches: Path, *flags: str) -> None:
        env = os.environ.copy()
        env["LEAN_PATH"] = str(caches) + os.pathsep + env.get("LEAN_PATH", "")
        subprocess.run(["lean", "-DwarningAsError=true", *flags, path], cwd=store, env=env, check=True)

    def compile_module(self, store: Path, path: str, caches: Path) -> None:
        olean = caches / Path(path).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        self.lean(store, path, caches, "-o", str(olean))

    def lean_probe(self, store: Path, code: str, caches: Path) -> None:
        # A separate source root keeps the canonical store inventory intact.
        path = self.directory / "Probe.lean"
        path.write_text(code)
        self.lean(store, str(path), caches)

    @unittest.skipUnless(KERNEL, "pass --kernel under lake env to run Lean checks")
    def test_kernel_imports_and_file_observations(self):
        data = bytearray(37)
        data[0], data[7], data[8], data[32] = 0x11, 0xca, 0xfe, 0x33
        source, store = self.store("Sparse", bytes(data))
        cache = self.directory / "oleans"
        modules = list(registry(store))

        first_leaf = modules[0]["source_path"]
        self.compile_module(store, first_leaf, cache)
        self.lean_probe(store, """
module
import Generated.LeanHdd.Sparse.Leaf_00000000

open Silmaril Generated.LeanHdd.Sparse.Leaf_00000000

example : page_00000001 = 0xca000000 := rfl
example : tree.readRange 7 1 = KBytes.leaf 1 0xca := by
  exact source_00000001_00 3 1 (by decide) (by decide)
""", cache)
        for artifact in modules[1:]:
            self.compile_module(store, artifact["source_path"], cache)
        self.lean_probe(store, """
module
import Generated.LeanHdd.Sparse

open Silmaril
open Generated.LeanHdd.Sparse

example : file.toList.length = 37 := length_toList
example : file.readByte 37 = 0 := readByte_eof (by decide)
example : file.readRange 128 4 = KBytes.empty := readRange_eof (by decide) 4
example : (file.readRange 6 5).toList = [0, 0xca, 0xfe, 0, 0] := by decide +kernel
example : (file.readRange 15 7).toList = [0, 0, 0, 0, 0, 0, 0] := by decide +kernel
example : (file.readRange 32 2).toList = [0x33, 0] := by decide +kernel
example : (file.readRange 35 8).toList = [0, 0] := by decide +kernel
example : (file.readPadded 35 4).toList = [0, 0, 0, 0] := by decide +kernel
example : (file.readAligned 4 0).val = 0xfeca00000000000011 := by decide +kernel

example : file.readRange 32 2 = KBytes.leaf 2 0x33 :=
  calc
    _ = tree.readRange 32 2 := readRange_inFile (by decide) (by decide)
    _ = Tile_02_00000001.tree.readRange 0 2 :=
      route_Tile_02_00000001 0 2 (by decide) (by decide)
    _ = Tile_01_00000002.tree.readRange 0 2 :=
      Tile_02_00000001.route_Tile_01_00000002 0 2 (by decide) (by decide)
    _ = Leaf_00000004.tree.readRange 0 2 :=
      Tile_01_00000002.route_Leaf_00000004 0 2 (by decide) (by decide)
    _ = _ := Leaf_00000004.source_00000008_00 0 2 (by decide) (by decide)
""", cache)
        verify(source, store)

    @unittest.skipUnless(KERNEL, "pass --kernel under lake env to run Lean checks")
    def test_kernel_dense_tiny_and_empty(self):
        data = bytes(range(1, 256)) * 17 + b"\0"
        _, dense = self.store("Dense", data, page_size=4096, leaf_bytes=8192)
        _, empty = self.store("Empty", b"")
        cache = self.directory / "oleans"
        for store in (dense, empty):
            for entry in registry(store):
                self.compile_module(store, entry["source_path"], cache)
        offset = 4094
        expected = ", ".join(str(byte) for byte in data[offset:offset + 5])
        self.lean_probe(dense, f"""
module
import Generated.LeanHdd.Dense
import Generated.LeanHdd.Empty

open Generated.LeanHdd

example : Dense.fileLength = {len(data)} := rfl
example : (Dense.file.readRange {offset} 5).toList = [{expected}] := by decide +kernel
example : (Dense.file.readRange {len(data) - 1} 3).toList = [0] := by decide +kernel
example : Empty.file.toList = [] := by decide +kernel
example : (Empty.file.readPadded 0 2).toList = [0, 0] := by decide +kernel
""", cache)


if __name__ == "__main__":
    unittest.main()
