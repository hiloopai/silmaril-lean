"""Differential check of `wax-lean` against the reference Wax compiler and wasm-tools.

Usage: python3 -I tests/wax/differential.py WAX_LEAN WAX WASM_TOOLS

* WAX_LEAN: the `wax-lean` executable built from this repository.
* WAX: the reference compiler, release `wax` 0.3.0 (https://github.com/ocsigen/wax/releases/tag/v0.3.0,
  `wax-linux-x86_64`, SHA-256 listed in the release's SHA256SUMS).
* WASM_TOOLS: `wasm-tools` (https://github.com/bytecodealliance/wasm-tools), an independent
  implementation used to validate our binaries and to re-assemble our WAT.

For every `tests/wax/valid/*.wax`:
  1. our binary equals the reference binary with its custom sections removed (byte for byte);
  2. `wasm-tools validate` accepts our binary;
  3. `wasm-tools parse` of our WAT text gives our binary back (byte for byte).
For every `tests/wax/invalid/*.wax`, both compilers reject the file.
"""

import pathlib
import subprocess
import sys
import tempfile


def leb(data, pos):
    result, shift = 0, 0
    while True:
        byte = data[pos]
        pos += 1
        result |= (byte & 0x7F) << shift
        shift += 7
        if byte < 0x80:
            return result, pos


def strip_custom(data):
    """The module with every custom section (id 0) removed."""
    assert data[:8] == b"\x00asm\x01\x00\x00\x00", "not a core module"
    out, pos = bytearray(data[:8]), 8
    while pos < len(data):
        start = pos
        section_id = data[pos]
        size, body = leb(data, pos + 1)
        pos = body + size
        if section_id != 0:
            out += data[start:pos]
    return bytes(out)


def run(args):
    return subprocess.run(args, capture_output=True)


def main():
    wax_lean, wax, wasm_tools = sys.argv[1:4]
    root = pathlib.Path(__file__).resolve().parent
    failures = []
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        for case in sorted((root / "valid").glob("*.wax")):
            ours = tmp / (case.stem + ".lean.wasm")
            ref = tmp / (case.stem + ".ref.wasm")
            wat = tmp / (case.stem + ".lean.wat")
            back = tmp / (case.stem + ".back.wasm")
            r = run([wax_lean, str(case), "-o", str(ours)])
            if r.returncode != 0:
                failures.append(f"{case.name}: wax-lean failed: {r.stderr.decode()}")
                continue
            r = run([wax, str(case), "-o", str(ref)])
            if r.returncode != 0:
                failures.append(f"{case.name}: wax failed: {r.stderr.decode()}")
                continue
            if ours.read_bytes() != strip_custom(ref.read_bytes()):
                failures.append(f"{case.name}: binary differs from the reference")
            r = run([wasm_tools, "validate", str(ours)])
            if r.returncode != 0:
                failures.append(f"{case.name}: wasm-tools validate: {r.stderr.decode()}")
            r = run([wax_lean, str(case), "-f", "wat", "-o", str(wat)])
            if r.returncode != 0:
                failures.append(f"{case.name}: wax-lean -f wat failed: {r.stderr.decode()}")
                continue
            r = run([wasm_tools, "parse", str(wat), "-o", str(back)])
            if r.returncode != 0 or back.read_bytes() != ours.read_bytes():
                failures.append(f"{case.name}: wasm-tools parse of our WAT differs")
            print(f"ok   {case.name}")
        for case in sorted((root / "invalid").glob("*.wax")):
            a = run([wax_lean, str(case), "-o", str(tmp / "x.wasm")]).returncode
            b = run([wax, str(case), "-o", str(tmp / "y.wasm")]).returncode
            if a == 0 or b == 0:
                failures.append(f"{case.name}: accepted (wax-lean {a}, wax {b})")
            else:
                print(f"ok   {case.name} (rejected by both)")
    for f in failures:
        print("FAIL", f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
