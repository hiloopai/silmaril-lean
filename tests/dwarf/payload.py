"""Compare individual Info attribute positions and forms with GNU readelf."""

import difflib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

# readelf --wide gives symbolic form names. DWARF 5 table 7.6 numbers.
FORMS = """
- addr - block2 block4 data2 data4 data8
string block block1 data1 flag sdata strp udata
ref_addr ref1 ref2 ref4 ref8 ref_udata indirect sec_offset
exprloc flag_present strx addrx ref_sup4 strp_sup data16 line_strp
ref_sig8 implicit_const loclistx rnglistx ref_sup8 strx1 strx2 strx3
strx4 addrx1 addrx2 addrx3 addrx4
""".split()

SOURCE = """
struct data { int x, y, z, a, b, c, d, e; };
struct data global;
int add(int left, int right) { return left + right; }
int main(void) { return add(global.x, global.b); }
"""


def run(*args):
    return subprocess.check_output(
        args, cwd=ROOT, text=True, env={**os.environ, "LC_ALL": "C"}
    )


def expected(d):
    rows = []
    for line in run("readelf", "--wide", "--debug-dump=info", d / "exe").splitlines():
        die = re.match(r"\s*<\d+><([0-9a-f]+)>: Abbrev Number: (\d+)", line)
        if die:
            rows.append(f"D {int(die[1], 16)} {int(die[2])}")
        attr = re.match(r"\s*<([0-9a-f]+)>\s+DW_AT_\w+\s*:\s*\((\w+)\)\s*(.*)", line)
        if attr:
            form = FORMS.index(attr[2])
            suffix = f" {int(attr[3].split()[0], 0)}" if form == 0x21 else ""
            rows.append(f"A {int(attr[1], 16)} {form}{suffix}")
    rows.append(f"E {(d / 'info').stat().st_size}")
    return rows


def main():
    constants = 0
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "sample.c").write_text(SOURCE)
        for cc in ("gcc", "clang"):
            for version in (4, 5):
                for width in (32, 64):
                    label = f"{cc} v{version} DWARF{width}"
                    run(cc, f"-gdwarf-{version}", f"-gdwarf{width}", "-O0",
                        d / "sample.c", "-o", d / "exe")
                    run("objcopy", "--dump-section", f".debug_info={d / 'info'}",
                        "--dump-section", f".debug_abbrev={d / 'abbrev'}",
                        d / "exe", d / "copy")
                    reference = expected(d)
                    actual = run("lake", "env", "lean", "-DwarningAsError=true",
                                 "-DautoImplicit=false", "--run", "examples/dwarf/Payload.lean",
                                 d).splitlines()
                    if reference != actual:
                        diff = difflib.unified_diff(reference, actual, "readelf", "Lean")
                        raise SystemExit(label + "\n" + "\n".join(diff))
                    attrs = [row for row in reference if row.startswith("A ")]
                    implicit = sum(row.split()[2] == "33" for row in attrs)
                    constants += implicit
                    if not attrs:
                        raise SystemExit(f"{label} produced no attributes")
                    print(f"{label}: {len(attrs)} attributes, {implicit} implicit constants")
    if not constants:
        raise SystemExit("No compiler fixture exercised DW_FORM_implicit_const")


if __name__ == "__main__":
    main()
