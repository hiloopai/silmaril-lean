"""Compare the GCC inline entry-view form, value and paired PC with readelf."""

from pathlib import Path
import re
import runpy
import tempfile

helpers = runpy.run_path(str(Path(__file__).with_name("gnu_views.py")))
run, field = helpers["run"], helpers["field"]


def compare(path, bits, statements, expected):
    # These source statements can share one machine address.
    src = path / "many.c"
    src.write_text("static inline unsigned add(unsigned x) { unsigned t = x + 1; return t; }\n"
                   "unsigned f(unsigned x) {\n" + "  x = x;\n" * statements +
                   "  return add(x);\n}\nint main(void) { return f(3); }\n")
    exe = path / "exe"
    run("gcc", "-O2", "-gdwarf-5", f"-gdwarf{bits}", "-gvariable-location-views",
        "-ginline-points", src, "-o", exe)
    run("objcopy", "--dump-section", f".debug_info={path / 'info'}",
        "--dump-section", f".debug_abbrev={path / 'abbrev'}", exe, path / "copy")
    dump = run("readelf", "-W", "-wN", "-wi", exe)
    records = re.split(r"<\d+><([0-9a-f]+)>: Abbrev Number:", dump)
    rows = []
    for offset, body in zip(records[1::2], records[2::2]):
        if "DW_AT_GNU_entry_view" in body:
            if "(DW_TAG_inlined_subroutine)" not in body:
                raise ValueError("unexpected view owner")
            n = field(body, "GNU_entry_view", f"data{expected}")
            if expected == 2 and n < 256:
                raise ValueError("expected a view larger than a byte")
            pc = field(body, "entry_pc", "addr")
            rows.append(f"{int(offset, 16)} {expected} {n} {pc}")
    if not rows or "DW_AT_GNU_locviews" not in dump:
        raise ValueError("missing inline entry or companion location pair")
    actual = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "--run", "examples/dwarf/EntryWidth.lean", path, str(expected)).splitlines()
    if actual != rows:
        raise ValueError(f"expected {rows}, got {actual}")
    print(f"GCC DWARF{bits} data{expected}, views {[int(r.split()[2]) for r in rows]}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for bits in (32, 64):
            compare(Path(tmp), bits, 2, 1)
            compare(Path(tmp), bits, 280, 2)
