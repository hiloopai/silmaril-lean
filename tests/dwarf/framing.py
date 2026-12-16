"""Check restartable DWARF framing against compiler output and GNU readelf."""

import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = runpy.run_path(str(ROOT / "tests/dwarf/traversal.py"))["reference"]
ENV = {**os.environ, "LC_ALL": "C"}

SOURCE = """
static inline int mix(int x) {
    int temp = x * 2;
    return temp + 3;
}
int calc(int n) {
    int sum = 0;
    for (int i = 0; i < n; ++i)
        sum += mix(i);
    return sum;
}
"""


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, env=ENV, text=True)


def extract(d):
    run("objcopy", "--dump-section", f".debug_info={d / 'info'}",
        "--dump-section", f".debug_abbrev={d / 'abbrev'}", d / "exe", d / "copy")


def actual(d, mode, client="Framing"):
    return run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", f"examples/dwarf/{client}.lean", d, mode).splitlines()


def expected(d):
    rows = []
    for row in REFERENCE(d / "exe", d, "info"):
        key, *fields = row.split()
        if key == "H":
            unit, first, _, _ = fields
            rows.append(f"{unit} {unit} {first} H")
        elif key == "D":
            start, stop, code = fields
            rows.append(f"{unit} {start} {stop} {code}")
    return rows


def small(d, packed=False):
    (d / "impl.c").write_text(SOURCE)
    (d / "main.c").write_text("int calc(int); int main(void) { return calc(4); }\n")
    # Avoid GNU call-site tags at the call from main in DWARF 4.
    run("gcc", "-g0", "-c", d / "main.c", "-o", d / "main.o")
    for cc, mode in (("gcc", "opaque"), ("clang", "strict")):
        for version in (4, 5):
            for width in (32, 64):
                extra = ["-O2", "-gvariable-location-views"] if mode == "opaque" else ["-O0"]
                run(cc, *extra, f"-gdwarf-{version}", f"-gdwarf{width}",
                    d / "impl.c", d / "main.o", "-o", d / "exe")
                extract(d)
                if mode == "opaque":
                    info = run("readelf", "-wN", "-wi", d / "exe")
                    for attr in ("DW_AT_GNU_entry_view", "DW_AT_GNU_locviews"):
                        if attr not in info:
                            raise ValueError(f"fixture did not exercise {attr}")
                target = expected(d)
                if actual(d, mode) != target:
                    raise ValueError(f"record mismatch in {cc} v{version} DWARF{width}")
                if packed and actual(d, "stream", "Packed") != target:
                    raise ValueError(f"packed mismatch in {cc} v{version} DWARF{width}")
                print(f"{cc} v{version} DWARF{width} {mode}, {len(target)} records", flush=True)


def large(d, packed=False):
    # A single wide structure exercises restarts within one child list.
    count = 100_000
    with (d / "large.c").open("w") as f:
        f.write("struct wide {\n")
        for i in range(count):
            f.write(f"int field_{i};\n")
        f.write("} global;\nint main(void) { return global.field_0; }\n")
    run("gcc", "-gdwarf-5", "-O0", d / "large.c", "-o", d / "exe")
    extract(d)
    members = units = 0
    chosen = end = None
    pattern = re.compile(r"<\d+><([0-9a-f]+)>: Abbrev Number: (\d+)")
    with subprocess.Popen(["readelf", "-wN", "-wi", d / "exe"], text=True,
                          env=ENV, stdout=subprocess.PIPE) as dump:
        for line in dump.stdout:
            units += " Unit @ offset " in line
            match = pattern.search(line)
            if match:
                pos, code = int(match[1], 16), int(match[2])
                if chosen and end is None:
                    end = pos
                if "(DW_TAG_member)" in line:
                    members += 1
                    if members == count:
                        chosen = pos, code
        if dump.wait() or units != 1 or members != count or end is None:
            raise ValueError("missing single large CU or last member")
    pos, code = chosen
    if actual(d, str(pos)) != [f"0 {pos} {end} {code}"]:
        raise ValueError("late DIE mismatch")
    if packed and actual(d, str(pos), "Packed") != [f"0 {pos} {end} {code}"]:
        raise ValueError("late packed DIE mismatch")
    print(f"gcc v5 single CU, {count} members, last span [{pos}, {end}), code {code}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--packed", action="store_true", help="compare packed pages as well")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        small(Path(tmp), args.packed)
        large(Path(tmp), args.packed)
