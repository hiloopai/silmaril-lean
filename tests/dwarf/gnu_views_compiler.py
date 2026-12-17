"""Linux x86-64 GNU views at three source states sharing one entry PC."""

from pathlib import Path
import re
import tempfile

from elftools.elf.elffile import ELFFile

from location_compilers import run, snapshot


SOURCE = """volatile int value = INPUT;
__attribute__((noinline)) int calc(int a) {
  int n = 7;
  n = 19;
  n = a;
  return n + 1;
}
int main(void) { return calc(value); }
"""


def line_views(exe, pc):
    """Use statement rows independently of the view and location streams."""
    result = {}
    for line in run("readelf", "-wL", exe).splitlines():
        match = re.fullmatch(r"views\.c\s+(\d+)\s+(0x[0-9a-f]+)\s+(\d+)\s+x\s*", line)
        if not match or int(match[2], 16) != pc:
            continue
        number = int(match[1])
        if number in result:
            raise ValueError("ambiguous statement")
        result[number] = int(match[3])
    # At the start of each statement the previous assignment has completed.
    views = [
        result[SOURCE.splitlines().index(text) + 1]
        for text in ("  n = 19;", "  n = a;", "  return n + 1;")
    ]
    if not 0 < views[0] < views[1] < views[2]:
        raise ValueError("expected three increasing views of the entry PC")
    return views


def named(dies, tag, name):
    (match,) = [
        d for d in dies if d.tag == tag and d.attributes["DW_AT_name"].value == name
    ]
    return match


def check(width, value, path):
    src, exe = path / "views.c", path / "views"
    src.write_text(SOURCE)
    run(
        "gcc",
        "-O2",
        "-gdwarf-5",
        f"-gdwarf{width}",
        "-gvariable-location-views",
        "-no-pie",
        f"-DINPUT={value}",
        src,
        "-o",
        exe,
    )
    with exe.open("rb") as f:
        elf = ELFFile(f)
        (symbol,) = elf.get_section_by_name(".symtab").get_symbol_by_name("calc")
        pc, end = symbol["st_value"], symbol["st_value"] + symbol["st_size"]
        (cu,) = elf.get_dwarf_info().iter_CUs()
        if (cu["version"], cu["address_size"], cu.structs.dwarf_format) != (
            5,
            8,
            width,
        ):
            raise ValueError("unexpected CU profile")
        calc = named(cu.iter_DIEs(), "DW_TAG_subprogram", b"calc")
        attrs = named(calc.iter_children(), "DW_TAG_variable", b"n").attributes
        low = cu.get_top_DIE().attributes["DW_AT_low_pc"].value
        views = attrs["DW_AT_GNU_locviews"].value
        locations = attrs["DW_AT_location"].value
        (path / "lists").write_bytes(elf.get_section_by_name(".debug_loclists").data())
        (path / "frame").write_bytes(bytes(calc.attributes["DW_AT_frame_base"].value))
    points = line_views(exe, pc)
    regs = snapshot(path, exe, pc)
    run(
        "lean",
        "-DautoImplicit=false",
        "-DwarningAsError=true",
        "--run",
        "tests/dwarf/GnuViewsCompiler.lean",
        path,
        *map(str, (width, low, views, locations, pc, end, value % (1 << 32), *points)),
        *regs,
    )
    print(f"GCC DWARF{width} input {value} passed at views {points}")


if __name__ == "__main__":
    for fmt in (32, 64):
        for argument in (3, -11):
            with tempfile.TemporaryDirectory() as tmp:
                check(fmt, argument, Path(tmp))
