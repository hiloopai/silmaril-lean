"""Check optimized locals on Linux x86-64. Run with lake env and pyelftools."""

from pathlib import Path
import tempfile

from elftools.dwarf.dwarf_expr import DWARFExprParser
from elftools.dwarf.locationlists import LocationExpr, LocationParser
from elftools.elf.elffile import ELFFile

from location_compilers import run, snapshot


SOURCE = """
volatile long saved = INPUT;
__attribute__((noinline)) long calc(long x, long y) {
  long maximum = x > y ? x : y;
  long shifted = x >> 2;
  long quotient = x / y;
  long square = x * x;
  saved = x;
  return x + y;
}
int main(void) { return calc(saved, 3); }
"""


def expressions(exe, version, wanted):
    with exe.open("rb") as f:
        elf = ELFFile(f)
        (symbol,) = elf.get_section_by_name(".symtab").get_symbol_by_name("calc")
        pc = symbol["st_value"]
        dwarf = elf.get_dwarf_info()
        (cu,) = dwarf.iter_CUs()
        if cu["version"] != version or cu["address_size"] != 8:
            raise ValueError("wrong CU profile")
        parser = LocationParser(dwarf.location_lists())
        opnames = DWARFExprParser(cu.structs)
        rows = {}
        for die in cu.iter_DIEs():
            if die.tag != "DW_TAG_variable":
                continue
            name = die.attributes["DW_AT_name"].value.decode()
            if name not in wanted:
                continue
            if name in rows:
                raise ValueError(f"duplicate local {name}")
            location = parser.parse_from_attribute(
                die.attributes["DW_AT_location"], version, die
            )
            if isinstance(location, LocationExpr):
                block = location.loc_expr
            else:
                # This fixture emits just one bounded row, without base changes.
                (row,) = location
                base = (
                    0
                    if row.is_absolute
                    else cu.get_top_DIE().attributes["DW_AT_low_pc"].value
                )
                if not base + row.begin_offset <= pc < base + row.end_offset:
                    raise ValueError(f"{name} unavailable at calc entry")
                block = row.loc_expr
            ops = {op.op_name for op in opnames.parse_expr(block)}
            if wanted[name] not in ops:
                raise ValueError(f"{name} no longer exercises {wanted[name]}")
            rows[name] = block
        if rows.keys() != wanted.keys():
            raise ValueError("fixture missing expected local expressions")
        return pc, rows


def check(cc, version, x, path):
    src = path / "locals.c"
    src.write_text(SOURCE)
    exe = path / "locals"
    run(cc, "-O2", f"-gdwarf-{version}", "-no-pie", f"-DINPUT={x}", src, "-o", exe)
    wanted = {"shifted": "DW_OP_shra", "quotient": "DW_OP_div", "square": "DW_OP_mul"}
    if cc == "gcc":
        wanted["maximum"] = "DW_OP_bra"
        wanted["square"] = "DW_OP_dup"
    pc, rows = expressions(exe, version, wanted)
    regs = snapshot(path, exe, pc)
    expected = {
        "maximum": max(x, 3),
        "shifted": x >> 2,
        "quotient": (abs(x) // 3) * (-1 if x < 0 else 1),
        "square": x * x,
    }
    cases = [
        ",".join(map(str, [name, expected[name] % (1 << 64), *block]))
        for name, block in rows.items()
    ]
    output = run(
        "lean",
        "-DautoImplicit=false",
        "-DwarningAsError=true",
        "--run",
        "tests/dwarf/ControlCompiler.lean",
        str(version),
        str(pc),
        *regs,
        *cases,
    )
    print(f"{cc} DWARF {version} input {x} passed for {', '.join(rows)}")
    return rows.get("maximum"), output.strip()


if __name__ == "__main__":
    for compiler in ("gcc", "clang"):
        for dwarf_version in (4, 5):
            got = []
            for input_value in (-17, 17):
                with tempfile.TemporaryDirectory() as tmp:
                    got.append(check(compiler, dwarf_version, input_value, Path(tmp)))
            if compiler == "gcc":
                (first, a), (second, b) = got
                if first != second or {a, b} != {"taken", "fallthrough"}:
                    raise ValueError("did not cover both paths of the same GCC branch")
