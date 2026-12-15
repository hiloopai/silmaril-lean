"""Optional integration tests using live SLEIGH listings."""
import argparse
import json
import os
import subprocess
import unittest

from run import compare, raw_request
from sleigh import lift
from test import CMD, HERE


class SleighTests(unittest.TestCase):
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
