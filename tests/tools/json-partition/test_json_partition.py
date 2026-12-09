#!/usr/bin/env python3
"""Generator and untrusted-checker regressions for tools/json-partition.

The Lean examples, not these tests, check grammar: see
Silmaril/Formats/JsonWire/Manifest/Examples.lean and
Silmaril/Machine/HDD/JsonManifest/Examples.lean.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import unittest

TOOL = Path(__file__).resolve().parents[3] / "tools" / "json-partition"
sys.path.insert(0, str(TOOL))

import json_partition as jp  # noqa: E402

FIXTURES = TOOL / "fixtures"


def fixture(name: str) -> bytes:
    return (FIXTURES / name).read_bytes()


def spans(manifest: dict, data: bytes) -> list[tuple[str, bytes]]:
    return [(t["kind"], data[t["offset"]:t["offset"] + t["length"]]) for t in manifest["tokens"]]


class Generation(unittest.TestCase):
    def test_fixtures_pass_every_untrusted_check(self):
        for name, fmt in (("tiny.json", "json"), ("tiny-edit.json", "json"),
                          ("tiny.jsonc", "jsonc"), ("tiny.jsonl", "jsonl")):
            data = fixture(name)
            manifest = jp.build(data, fmt, name, inline_bytes=True)
            report = jp.check(manifest, data)
            self.assertTrue(jp.ok(report), (name, report))
            self.assertIn("not checked", report["grammar"])
            self.assertEqual(b"".join(b for _, b in spans(manifest, data)), data)

    def test_deterministic(self):
        data = fixture("tiny.jsonl")
        self.assertEqual(json.dumps(jp.build(data, "jsonl", "a")), json.dumps(jp.build(data, "jsonl", "a")))
        self.assertEqual(jp.sample_jsonl(7, 1200), jp.sample_jsonl(7, 1200))

    def test_trivia_is_exact(self):
        data = fixture("tiny.json")
        tokens = spans(jp.build(data, "json", "t"), data)
        self.assertIn(("whitespace", b",\r\n\t"[1:]), tokens)
        self.assertIn(("whitespace", b"\r\n  "), tokens)
        self.assertEqual(tokens[-1], ("whitespace", b"\n"))

    def test_jsonc_comments(self):
        data = fixture("tiny.jsonc")
        tokens = spans(jp.build(data, "jsonc", "t"), data)
        self.assertIn(("comment", b"// note"), tokens)
        self.assertIn(("comment", b"/* inline */"), tokens)
        # The line feed after a line comment starts the next whitespace token.
        index = tokens.index(("comment", b"// note"))
        self.assertTrue(tokens[index + 1][1].startswith(b"\n"))
        with self.assertRaises(jp.InputError):
            jp.build(data, "json", "t")

    def test_utf8_offsets_are_bytes(self):
        data = '["é", "😀猫", "\\u00e9\\"", "\\ud83d\\ude00"]'.encode()
        tokens = [t for t in jp.build(data, "json", "t")["tokens"] if t["kind"] == "string"]
        self.assertEqual([t["length"] for t in tokens], [4, 9, 10, 14])
        self.assertEqual([t["offset"] for t in tokens], [1, 7, 18, 30])


class JsonLines(unittest.TestCase):
    def test_crlf_lf_and_unterminated_last_line(self):
        data = fixture("tiny.jsonl")
        manifest = jp.build(data, "jsonl", "t")
        ends = [data[t["offset"]:t["offset"] + t["length"]] for t in manifest["tokens"]
                if t["kind"] == "lineEnd"]
        self.assertEqual(ends, [b"\r\n", b"\n", b"\r\n"])
        lines = [n for n in manifest["nodes"] if n["parent"] == 0]
        self.assertEqual([n["tag"]["terminator"] for n in lines], ["\r\n", "\n", "\r\n", ""])
        self.assertEqual(lines[-1]["offset"] + lines[-1]["length"], len(data))

    def test_per_line_tokens_are_absolute_and_relative(self):
        data = b'1\r\n {"k": "\xc3\xa9"}\n'
        manifest = jp.build(data, "jsonl", "t")
        record = next(n for n in manifest["nodes"] if n["kind"] == "record" and n["offset"] == 3)
        self.assertEqual(record["rel_offset"], 0)
        string = next(n for n in manifest["nodes"] if n["kind"] == "string")
        self.assertEqual((string["offset"], string["length"]), (10, 4))
        member = manifest["nodes"][string["parent"]]
        self.assertEqual(string["rel_offset"], string["offset"] - member["offset"])

    def test_lone_cr_is_whitespace_and_blank_lines_are_marked(self):
        with self.assertRaises(jp.InputError):
            jp.build(b"1\r 2\n", "jsonl", "t")  # two values on one line
        manifest = jp.build(b"1\n\n 2", "jsonl", "t")
        self.assertEqual([n["kind"] for n in manifest["nodes"] if n["parent"] == 0],
                         ["line", "blankLine", "line"])

    def test_malformed_line_reports_absolute_offset(self):
        with self.assertRaises(jp.InputError) as caught:
            jp.build(b'{"a":1}\n[1,]\n', "jsonl", "t")
        self.assertEqual(caught.exception.offset, 11)


class MalformedInputs(unittest.TestCase):
    CASES = {
        b"": 0, b"[1,]": 3, b'"abc': 0, b'"\\x"': 1, b'"a\nb"': 2, b"01": 0, b"+1": 0,
        b"[1] 2": 4, b"tru": 0, b'{"a" 1}': 5, b'["\xc3"]': 2, b'"\xff"': 1,
        b"[1, 2": 5, b'"\\u12g4"': 1, b"[.5]": 1, b"1 // c": 2,
    }

    def test_rejected_with_offsets(self):
        for data, offset in self.CASES.items():
            with self.subTest(data=data):
                with self.assertRaises(jp.InputError) as caught:
                    jp.build(data, "json", "t")
                self.assertEqual(caught.exception.offset, offset)

    def test_jsonc_unterminated_comment(self):
        with self.assertRaises(jp.InputError):
            jp.build(b"[1 /* x", "jsonc", "t")

    def test_accepts_what_python_accepts(self):
        # A sanity cross-check only; Python's reader is outside the trust boundary.
        for text in ['{"a":[1,2,{"b":null}],"c":-0.0e+1}', '"\\ud800"', " [ ] ", "0", "-1E-2",
                     '{"a":1,"a":2}', "[1,]", "[01]", '"\t"', "{,}", "[1 2]", "nul"]:
            data = text.encode()
            try:
                json.loads(text)
                expected = True
            except ValueError:
                expected = False
            try:
                jp.build(data, "json", "t")
                actual = True
            except jp.InputError:
                actual = False
            self.assertEqual(actual, expected, text)


class NegativeManifests(unittest.TestCase):
    def setUp(self) -> None:
        self.data = fixture("tiny.json")
        self.manifest = jp.build(self.data, "json", "t", inline_bytes=True)

    def mutate(self, edit) -> dict:
        manifest = copy.deepcopy(self.manifest)
        edit(manifest)
        return jp.check(manifest, self.data)

    def assertFails(self, category: str, edit, only: bool = True) -> None:
        report = self.mutate(edit)
        self.assertTrue(report[category], (category, report))
        if only:
            others = [k for k, v in report.items() if k not in (category, "grammar") and v]
            self.assertEqual(others, [], report)

    def test_coverage(self):
        def gap(m):
            del m["tokens"][3]
            for i, t in enumerate(m["tokens"]):
                t["id"] = i
        report = self.mutate(gap)
        self.assertTrue(any("gap" in e for e in report["coverage"]))

        def overlap(m):
            m["tokens"][2]["length"] += 1
        self.assertTrue(any("overlap" in e for e in self.mutate(overlap)["coverage"]))

        def zero(m):
            m["tokens"][2]["length"] = 0
        self.assertTrue(self.mutate(zero)["coverage"])

        def reorder(m):
            m["tokens"][1], m["tokens"][2] = m["tokens"][2], m["tokens"][1]
        self.assertTrue(any("out of order" in e for e in self.mutate(reorder)["coverage"]))

        def kind(m):
            m["tokens"][0]["kind"] = "brace"
        self.assertFails("coverage", kind)

        def short(m):
            m["input"]["length"] += 1
        report = self.mutate(short)
        self.assertTrue(report["coverage"] and report["fidelity"])

    def test_fidelity(self):
        def digest(m):
            m["input"]["sha256"] = "0" * 64
        self.assertFails("fidelity", digest)

        def inline(m):
            m["tokens"][4]["hex"] = m["tokens"][4]["hex"][:-2] + "00"
        self.assertFails("fidelity", inline)

    def test_relabelled_kind_passes_untrusted_checks(self):
        # A wrong label is a grammar error: only the Lean reader check rejects it.
        def relabel(m):
            m["tokens"][1]["kind"] = "number"
        self.assertTrue(jp.ok(self.mutate(relabel)))

    def test_shape(self):
        def parent(m):
            m["nodes"][3]["parent"] = 999
        self.assertFails("shape", parent)

        def cycle(m):
            m["nodes"][1]["parent"] = 2
            m["nodes"][2]["parent"] = 1
        self.assertFails("shape", cycle)

        def order(m):
            m["nodes"][3]["order"] = 7
        self.assertFails("shape", order)

        def span(m):
            m["nodes"][3]["length"] += 1
        self.assertFails("shape", span)

        def relative(m):
            m["nodes"][3]["rel_offset"] += 1
        self.assertFails("shape", relative)

        def past(m):
            m["nodes"][3]["token_count"] = len(m["tokens"])
        self.assertFails("shape", past)

        def tag(m):
            m["nodes"][3]["tag"] = {"key": "x" * 300}
        self.assertFails("shape", tag)

        def roots(m):
            m["nodes"][1]["parent"] = None
        self.assertFails("shape", roots)

    def test_views_and_metadata(self):
        def view(m):
            m["views"][0]["length"] = len(self.data) + 1
        self.assertFails("views", view)

        def overlapping(m):
            m["views"].append({"id": 9, "name": "x", "offset": 0, "length": len(self.data)})
        self.assertTrue(jp.ok(self.mutate(overlapping)))

        def metadata(m):
            m["metadata"] = {"blob": "x" * 5000}
        self.assertFails("metadata", metadata)


class Pages(unittest.TestCase):
    def test_sample_straddles_a_512_byte_boundary(self):
        data = jp.sample_jsonl(jp.PAGES_SEED, jp.PAGES_SIZE)
        manifest = jp.build(data, "jsonl", "p")
        sidecar = jp.page_map(manifest, 512)
        self.assertEqual(sidecar["pages"], 3)
        self.assertGreaterEqual(len(sidecar["straddlers"]), 1)
        for cut in sidecar["cuts"]:
            token = manifest["tokens"][cut["token"]]
            self.assertEqual(token["offset"] + cut["cut"], cut["boundary"])
            self.assertTrue(0 < cut["cut"] < token["length"])
        inline = jp.page_map(manifest, 512, inline=True)
        marked = [t["id"] for t in inline["tokens"] if "pages" in t]
        self.assertEqual(marked, [s["token"] for s in sidecar["straddlers"]])

    def test_token_ending_at_boundary_is_not_cut(self):
        manifest = jp.build(b"[1234567,2]", "json", "t")
        self.assertEqual(jp.page_map(manifest, 8)["cuts"], [])
        self.assertEqual(jp.page_map(manifest, 4)["cuts"][0]["boundary"], 4)

    def test_bad_page_size(self):
        with self.assertRaises(ValueError):
            jp.page_map(jp.build(b"1", "json", "t"), 500)


class Packing(unittest.TestCase):
    def test_leaves_are_token_aligned_and_lossless(self):
        data = jp.sample_jsonl(3, 4096)
        manifest = jp.build(data, "jsonl", "p")
        boundaries = {t["offset"] for t in manifest["tokens"]} | {len(data)}
        for budget in (1, 64, 512, 1 << 20):
            source, leaf_spans = jp.pack(data, manifest, budget)
            self.assertEqual(b"".join(data[a:b] for a, b in leaf_spans), data)
            self.assertTrue(all(a in boundaries and b in boundaries for a, b in leaf_spans))
            longest = max(t["length"] for t in manifest["tokens"])
            self.assertTrue(all(b - a <= max(budget, longest) for a, b in leaf_spans))
        rows = jp.pack_metrics(data, manifest, [1, 1 << 20], 1 << 20)
        self.assertGreater(rows[0]["lean_token_proxy"], rows[1]["lean_token_proxy"])
        self.assertEqual(rows[1]["leaves"], 1)
        self.assertGreater(rows[1]["literal_digits"], 2 * len(data) - 2)
        self.assertFalse(jp.pack_metrics(data, manifest, [64], 100)[0]["within_limit"])

    def test_token_proxy(self):
        self.assertEqual(jp.lean_token_proxy("def x : KBytes := .leaf 3 0xabc -- note"), 9)


class Reuse(unittest.TestCase):
    def test_edit_moves_unchanged_subtrees(self):
        old = jp.build(fixture("tiny.json"), "json", "a")
        new = jp.build(fixture("tiny-edit.json"), "json", "b")
        result = jp.reuse(old, new)
        self.assertTrue(result["reused_moved"])
        moved = {m["node"] for m in result["reused_moved"]}
        kinds = {new["nodes"][i]["kind"] for i in moved}
        self.assertIn("member", kinds)
        # The edited string, its member and the ancestors get new definitions.
        self.assertEqual(len(result["new"]), 4)
        same = jp.reuse(old, old)
        self.assertEqual(len(same["reused_in_place"]), len(old["nodes"]))


class LeanData(unittest.TestCase):
    def test_lean_examples_are_current(self):
        self.assertEqual(jp.emit_lean(check_only=True), [])


if __name__ == "__main__":
    unittest.main()
