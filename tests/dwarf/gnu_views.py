"""Compare retained GNU pairs on linked GCC DWARF 5 units with GNU readelf."""

import difflib
import os
from pathlib import Path
import re
import subprocess
import tempfile

SOURCE = """
static inline unsigned scale(unsigned x) {
    unsigned t = 3 * x;
    return t ^ (x >> 2);
}
unsigned total(unsigned n) {
    unsigned sum = 0;
    for (unsigned i = 0; i < n; ++i)
        sum += scale(i) + scale(sum);
    return sum;
}
int main(void) { return total(4) & 7; }
"""

TAGS = {"formal_parameter": 5, "variable": 0x34, "inlined_subroutine": 0x1d}
PAIRS = {"locviews": ("sec_offset", "location", "sec_offset"),
         "entry_view": ("data1", "entry_pc", "addr")}


def run(*args):
    return subprocess.check_output(args, text=True, env={**os.environ, "LC_ALL": "C"})


def field(body, name, form):
    (value,) = re.findall(rf"DW_AT_{name}\s*:\s*\({form}\)\s+(\w+)", body)
    return int(value, 0)


def reference(exe):
    dump = run("readelf", "-W", "-wN", "-wi", exe)
    records = re.split(r"<\d+><([0-9a-f]+)>: Abbrev Number:", dump)
    rows = []
    for offset, body in zip(records[1::2], records[2::2]):
        for name in re.findall(r"DW_AT_GNU_(\w+)\s*:", body):
            form, peer, peer_form = PAIRS[name]
            tag = TAGS[re.search(r"DW_TAG_(\w+)", body)[1]]
            value = field(body, "GNU_" + name, form)
            companion = field(body, peer, peer_form)
            rows.append(f"{int(offset, 16)} {tag} {name} {value} {companion}")
    return rows


def compare(path, width, opt, mode):
    flags = (["-gvariable-location-views", "-ginline-points"] if mode == "views" else
             ["-gstrict-dwarf", "-gno-variable-location-views", "-gno-inline-points"])
    exe = path / "exe"
    run("gcc", "-gdwarf-5", f"-gdwarf{width}", opt, *flags, path / "total.c", "-o", exe)
    run("objcopy", "--dump-section", f".debug_info={path / 'info'}",
        "--dump-section", f".debug_abbrev={path / 'abbrev'}", exe, path / "copy")
    expected = reference(exe)
    actual = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "--run", "examples/dwarf/GnuViews.lean", path, mode).splitlines()
    if actual != expected:
        raise SystemExit("\n".join(difflib.unified_diff(expected, actual, "readelf", "Lean")))
    if mode == "views" and {row.split()[2] for row in expected} != set(PAIRS):
        raise ValueError("fixture must exercise both GNU extensions")
    if mode == "strict" and expected:
        raise ValueError("expected no GNU attributes")
    counts = {name: sum(row.split()[2] == name for row in expected) for name in PAIRS}
    print(f"GCC DWARF{width} {opt} {mode} {counts}", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "total.c").write_text(SOURCE)
        for bits in (32, 64):
            for level in ("-O1", "-O2"):
                compare(root, bits, level, "views")
            compare(root, bits, "-O2", "strict")
