"""Round-trip the decompiler fixtures through the reference Wax compiler.

usage: python3 -I tests/wax-full/decompile/roundtrip.py WAX WAX_DECOMPILE [FIXTURE_DIR]

For every FIXTURE_DIR/*.wat (default: tests/wax-full/decompile/valid):

1. assemble it with the reference compiler `WAX` (the `wax-linux-x86_64` asset of
   ocsigen/wax v0.3.0, commit a7cd5b17; check it against the release's SHA256SUMS);
2. decompile the binary with `WAX_DECOMPILE` (`lake build wax-decompile`);
3. compile the Wax text back to a binary with `WAX`;
4. require `WAX_DECOMPILE --same` to report that both binaries decode, with the
   repository's certified decoder, to the same `Wasm.Module`.

The comparison is on decoded modules: custom sections (the `name` section the
reference compiler writes), LEB128 widths and section framing are not part of a
module, and are not compared.
"""

import pathlib
import subprocess
import sys
import tempfile


def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True)


def main(argv):
    if len(argv) not in (3, 4):
        print(__doc__, file=sys.stderr)
        return 2
    wax, decompile = argv[1], argv[2]
    root = pathlib.Path(argv[3] if len(argv) == 4 else "tests/wax-full/decompile/valid")
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        out = pathlib.Path(tmp)
        for wat in sorted(root.glob("*.wat")):
            name = wat.stem
            wasm, text, again = out / f"{name}.wasm", out / f"{name}.wax", out / f"{name}.re.wasm"
            steps = [
                ("assemble", [wax, str(wat), "-o", str(wasm)]),
                ("decompile", [decompile, str(wasm), "-o", str(text)]),
                ("recompile", [wax, str(text), "-o", str(again)]),
                ("compare", [decompile, "--same", str(wasm), str(again)]),
            ]
            for step, cmd in steps:
                r = run(cmd)
                if r.returncode != 0:
                    print(f"{name}: {step} failed\n{r.stdout}{r.stderr}")
                    failures += 1
                    break
            else:
                print(f"{name}: same module")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
