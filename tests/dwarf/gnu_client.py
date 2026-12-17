"""Exercise a section-only GNU location client on two optimized GCC locals."""

from pathlib import Path
import re
import tempfile

from elftools.elf.elffile import ELFFile

from location_compilers import run, snapshot


SOURCE = """volatile int value = INPUT;
__attribute__((noinline)) int f(int a) {
  int n = 7;
  int m = 13;
  n = 19;
  m = 33;
  n = a;
  return n + m;
}
int main(void) { return f(value); }
"""


def points(exe, pc):
    rows = []
    for row in run("readelf", "-wL", exe).splitlines():
        m = re.fullmatch(r"locals\.c\s+(\d+)\s+(0x[0-9a-f]+)\s+(\d+)\s+x\s*", row)
        if m and int(m[2], 16) == pc and 4 <= int(m[1]) <= 8:
            rows.append((int(m[1]), int(m[3])))
    if [n for n, _ in rows] != list(range(4, 9)):
        raise ValueError("expected five statement rows at entry")
    return [v for _, v in rows]


def mutate(elf, path, width):
    # Only the negative cases use pyelftools DIE offsets. No field positions
    # or values from this parser are supplied to the Lean reader.
    (cu,) = elf.get_dwarf_info().iter_CUs()
    n, m = [d for d in cu.iter_DIEs() if "DW_AT_GNU_locviews" in d.attributes]
    raw = (path / "info").read_bytes()
    swap, alias = bytearray(raw), bytearray(raw)
    for attr in ("DW_AT_location", "DW_AT_GNU_locviews"):
        fields = []
        for d in (n, m):
            a = d.attributes[attr]
            span = slice(a.offset, a.offset + width // 8)
            if a.form != "DW_FORM_sec_offset" or raw[span] != a.value.to_bytes(
                width // 8, "little"
            ):
                raise ValueError("unexpected offset form or bytes")
            fields.append(span)
        x, y = fields
        swap[x], swap[y] = raw[y], raw[x]
        alias[y] = raw[x]
    (path / "swap").write_bytes(swap)
    (path / "alias").write_bytes(alias)


def check(width, argument, path):
    src, exe = path / "locals.c", path / "locals"
    src.write_text(SOURCE)
    run(
        "gcc",
        "-O2",
        "-gdwarf-5",
        f"-gdwarf{width}",
        "-gvariable-location-views",
        "-no-pie",
        f"-DINPUT={argument}",
        src,
        "-o",
        exe,
    )
    with exe.open("rb") as file:
        elf = ELFFile(file)
        (symbol,) = elf.get_section_by_name(".symtab").get_symbol_by_name("f")
        pc, stop = symbol["st_value"], symbol["st_value"] + symbol["st_size"]
        for name in ("info", "abbrev", "loclists"):
            (path / name).write_bytes(elf.get_section_by_name(f".debug_{name}").data())
        mutate(elf, path, width)
    views = points(exe, pc)
    run(
        "lean",
        "-DautoImplicit=false",
        "-DwarningAsError=true",
        "--run",
        "tests/dwarf/GnuClient.lean",
        path,
        *map(str, (width, pc, stop, argument % (1 << 32), *views)),
        *snapshot(path, exe, pc),
    )
    print(f"GCC DWARF{width} input {argument} passed at views {views}")


if __name__ == "__main__":
    for width in (32, 64):
        for arg in (3, -11):
            with tempfile.TemporaryDirectory() as tmp:
                check(width, arg, Path(tmp))
