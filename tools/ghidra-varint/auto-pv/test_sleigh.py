"""Optional integration tests using live SLEIGH listings."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace
import unittest

from irsb import lower
from run import compare, raw_request
from sleigh import lift, operation
from test import CMD, HERE


class SleighTests(unittest.TestCase):
    def test_negate_rejections(self):
        for data, alias in [("66f7d0", "AX"), ("48f7d3", "RBX")]:
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, "INT_NEGATE.*"+alias):
                lift(bytes.fromhex(data), 0)

        # Plain Python records for malformed shapes. No native pointers.
        def unique(n, offset=0):
            return SimpleNamespace(space=SimpleNamespace(name="unique"), size=n, offset=offset)

        for inputs in ([], [unique(4)], [unique(8), unique(8)], [unique(8, 1)]):
            with self.subTest(inputs=inputs), self.assertRaises(ValueError):
                operation(SimpleNamespace(opcode=SimpleNamespace(name="INT_NEGATE"),
                                          output=unique(8), inputs=inputs))

    def test_negate(self):
        check = os.getenv("AUTOPV_ANGR") == "1"
        mask = 2**64 - 1
        cases = [("48f7d0c3", x, mask ^ x) for x in (0, mask, 2**63, 2**63-1)]
        cases += [("f7d0c3", 2**63+1, 2**32-2), ("f617c3", 7, 7)]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "not.hex"
            cmd = [sys.executable, HERE/"run.py", "--require-success", "--sleigh", "hex",
                   "--fuel", "2", "--buffer", "80", "--reg", "cf=1", "--reg", "sf=1",
                   "--reg", "pf=1", "--reg", "of_=1", "--reg", "zf=1"]
            if check:
                cmd.append("--angr")
            for data, x, expected in cases:
                with self.subTest(data=data, x=x):
                    path.write_text(data)
                    out = json.loads(subprocess.check_output(cmd + ["--reg", f"rax={x}", path]))
                    if check:
                        self.assertTrue(out["angr_checked"])
                    self.assertEqual(out["result"]["regs"], out["request"]["regs"] | {"rax": expected})
                    events = out["result"]["memory"]["events"]
                    self.assertEqual([(e["kind"], e["value"]) for e in events],
                                     [("load", 128), ("store", 127)] if data == "f617c3" else [])

            # AL reads are supported, but Codec deliberately faults on AL writes.
            path.write_text("f6d0c3")
            failed = subprocess.run(cmd + [path], capture_output=True, text=True)
            self.assertEqual(failed.returncode, 1)
            self.assertEqual(json.loads(failed.stdout)["result"]["error"], "unsupported")

    def test_rejections(self):
        for data, message in [("0fbcc1", "CBRANCH.*relative"), ("89d8", "COPY.*EBX"),
                              ("66b80100", "COPY.*AX"), ("ffd0", "CALLIND"),
                              ("90b8", "IMARK.*truncated")]:
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, message):
                lift(bytes.fromhex(data), 0x1000)
        with self.assertRaisesRegex(ValueError, "wrapping"):
            lift(b"\x90", 2**64-1)

    def test_execution(self):
        args = argparse.Namespace(input=HERE/"loop.hex", sleigh="hex", base=0x1000,
                                  pc=None, fuel=14, reg=[], buffer=None)
        loop = raw_request(args)
        self.assertEqual(loop["program"][4]["ops"][-1]["CBRANCH"]["target"], 0x1005)
        args.input = HERE.parent/"codec"/"codec.hex"
        args.base, args.pc, args.fuel, args.reg = 0, 192, 1000, ["rsi=300"]
        codec = raw_request(args)
        self.assertEqual(len(codec["program"]), 194)
        self.assertEqual(sum(len(i["ops"]) for i in codec["program"]), 1994)
        args.pc, args.reg, args.buffer = 272, ["rsi=32"], "82 2c"
        requests = [loop, codec, raw_request(args), loop | dict(fuel=13)]
        for data in ("ebfc", "488b07", "0fb607"):
            requests.append(loop | dict(program=lift(bytes.fromhex(data), loop["pc"])))
        output = subprocess.check_output(CMD, input="\n".join(map(json.dumps, requests)),
                                         text=True)
        check = os.getenv("AUTOPV_ANGR") == "1"
        # Reuse the same trusted Lean output. Each lower must complete both
        # structural checks without accumulating C IR in this process.
        blocks = json.loads(output.splitlines()[1])["blocks"]
        for _ in range(8):
            code, labels, entry = lower(blocks, codec["pc"])
            self.assertEqual(len(code), 194)
            self.assertEqual(labels[entry], 192)
        a, b, decoded, *faults = [compare(q, json.loads(line), angr_check=check)["result"]
                         for q, line in zip(requests, output.splitlines(), strict=True)]
        self.assertEqual([(e["kind"], e["value"]) for e in a["memory"]["events"]],
                         [(k,v) for v in (2,1,0) for k in ("store","load")])
        self.assertEqual(decoded["memory"]["bytes"][32:40], list((300).to_bytes(8, "little")))
        self.assertEqual(b["regs"]["rax"], 2)
        self.assertEqual(b["memory"]["bytes"][16:18], [130, 44])
        self.assertEqual([f["error"] for f in faults],
                         ["exhausted", "badPC", "badWidth", {"uninitialized": {"addr": 16}}])


if __name__ == "__main__":
    unittest.main()
