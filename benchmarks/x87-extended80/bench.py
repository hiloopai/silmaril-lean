"""Compare resident words, packed images, and conversion in native code and Lean's kernel."""
import csv
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from harness import HARNESS

OPS = ("words", "packed", "split", "roundedWords", "roundedPacked")


def sample(i):
    return i * 40503 % 2**16, i * 11400714819323198485 % 2**64


def digest(op, i):
    if op.startswith("rounded"):
        # PC 53 drops 11 bits. None of these inputs carries into the next binade.
        q, rem = divmod(17 * i, 2048)
        up = rem > 1024 or (rem == 1024 and q % 2 == 1)
        return 65536 * (i % 2) + 2 * 16383 + 1 + up
    hi, lo = sample(i)
    return 2 * hi + (lo >> 63)


def native():
    output = subprocess.check_output([".lake/build/bin/x87-bench"], text=True)
    rows = list(csv.DictReader(io.StringIO(output)))
    assert len(rows) == 5 * len(OPS)
    for row in rows:
        op = row["operation"]
        count = int(row["count"])
        expected = (count // 1024) * sum(digest(op, i) for i in range(1024))
        assert int(row["checksum"]) == expected, row
        print(f"native,{op},{row['trial']},{count},{row['nanoseconds']},{expected}")


def kernel(path):
    src = """module
public meta import Lean.Elab.Command
import X87Bench
set_option Elab.async false
set_option maxRecDepth 16384
""" + HARNESS
    cases = []
    for op in OPS:
        args = []
        expected = 0
        for j in range(16 if op.startswith("rounded") else 128):
            i = j * 61 % 1024
            hi, lo = sample(i)
            if op == "words":
                arg = f"⟨{hi}, {lo}⟩"
            elif op in ("packed", "split"):
                arg = f"{hi * 2**64 + lo}#80"
            else:
                arg = str(i)
            args.append(f"Bench.{op} {arg}")
            expected += digest(op, i)
        src += f"\ndef sum_{op} : Nat := [{', '.join(args)}].sum\n"
        cases.append((op, len(args), expected))
    schedule = []
    for trial in range(6):
        for op, count, expected in cases[::1 if trial % 2 == 0 else -1]:
            src += f"#kernel_time sum_{op} = {expected}\n"
            schedule.append((op, trial, count, expected))
    path.write_text(src)
    output = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                            text=True, stdout=subprocess.PIPE)
    if output.returncode:
        sys.exit(output.stdout)
    times = re.findall(r"KERNEL_MS ([\d.]+)", output.stdout)
    for (op, trial, count, expected), ms in zip(schedule, times, strict=True):
        if trial > 0:
            print(f"kernel,{op},{trial},{count},{round(float(ms) * 1e6)},{expected}")


def main():
    with tempfile.TemporaryDirectory() as temp:
        # Add an optional executable to the current root project for this build only.
        config = Path(temp) / "bench.toml"
        config.write_text(Path("lakefile.toml").read_text() + """
[[lean_exe]]
name = "x87-bench"
srcDir = "benchmarks/x87-extended80"
root = "X87Bench"
""")
        subprocess.run(["lake", "-f", str(config), "build", "--wfail", "x87-bench"],
                       stdout=sys.stderr, check=True)
        print("engine,operation,trial,count,nanoseconds,checksum")
        native()
        kernel(Path(temp) / "Kernel.lean")


if __name__ == "__main__":
    main()
