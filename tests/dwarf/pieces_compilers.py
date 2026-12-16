"""Observe optimized pairs at Linux x86-64 function entry. Requires pyelftools."""

from pathlib import Path
import tempfile

from elftools.dwarf.dwarf_expr import DWARFExprParser
from elftools.dwarf.locationlists import LocationExpr, LocationParser
from elftools.elf.elffile import ELFFile

from location_compilers import run, snapshot


SOURCE = """
volatile long input = INPUT;
typedef struct { long left, right; } Pair;
__attribute__((noinline)) long calc(long x, long y) {
  Pair nums = {x, y};
  Pair narrow = {(signed char)x, (int)y};
  Pair values = {x > y ? x : y, x*x};
  input = x;
  return x+y;
}
int main(void) { return calc(input,3); }
"""


def csv(xs):
    return ",".join(map(str, xs))


def inspect(elf, cc, version, path):
    (symbol,) = elf.get_section_by_name(".symtab").get_symbol_by_name("calc")
    pc = symbol["st_value"]
    dwarf = elf.get_dwarf_info()
    (cu,) = dwarf.iter_CUs()
    if cu["version"] != version or cu["address_size"] != 8:
        raise ValueError("wrong CU profile")
    unit = cu.get_top_DIE().attributes
    low = unit["DW_AT_low_pc"].value
    types = []
    functions = []
    for die in cu.iter_DIEs():
        attrs = die.attributes
        if die.tag == "DW_TAG_base_type":
            encoding = attrs["DW_AT_encoding"].value
            if encoding in (5, 6, 7, 8):
                types.append(
                    csv(
                        [
                            die.offset - cu.cu_offset,
                            attrs["DW_AT_byte_size"].value,
                            encoding,
                        ]
                    )
                )
        if die.tag == "DW_TAG_subprogram" and attrs["DW_AT_name"].value == b"calc":
            functions.append(die)
    (calc,) = functions
    rows = {}
    ops = {}
    parser = LocationParser(dwarf.location_lists())
    for die in calc.iter_children():
        if die.tag != "DW_TAG_variable":
            continue
        name = die.attributes["DW_AT_name"].value.decode()
        if name in rows:
            raise ValueError("duplicate local")
        loc = die.attributes["DW_AT_location"]
        parsed = parser.parse_from_attribute(loc, version, die)
        ref = "-"
        if isinstance(parsed, LocationExpr):
            block = parsed.loc_expr
        else:
            (row,) = parsed
            base = 0 if row.is_absolute else low
            if not base + row.begin_offset <= pc < base + row.end_offset:
                raise ValueError("local unavailable at entry")
            block = row.loc_expr
            if loc.form == "DW_FORM_loclistx":
                ref = csv([unit["DW_AT_loclists_base"].value, loc.raw_value])
            elif loc.form == "DW_FORM_sec_offset":
                ref = str(loc.value)
            else:
                raise ValueError("unexpected location reference")
        rows[name] = (ref, block)
        ops[name] = [op.op_name for op in DWARFExprParser(cu.structs).parse_expr(block)]
        if ops[name].count("DW_OP_piece") != 2:
            raise ValueError("expected two pieces")
    if rows.keys() != {"nums", "narrow", "values"}:
        raise ValueError("missing fixture locals")
    if cc == "gcc" and "DW_OP_bra" not in ops["values"]:
        raise ValueError("missing conditional piece")
    if cc == "clang":
        if ops["values"][0] != "DW_OP_piece" or rows["nums"][0] == "-":
            raise ValueError("missing hole or location list")
        if version == 5 and "DW_OP_convert" not in ops["narrow"]:
            raise ValueError("missing integer conversions")
    section = elf.get_section_by_name(
        ".debug_loclists" if version == 5 else ".debug_loc"
    )
    if section:
        (path / "locations").write_bytes(section.data())
    frame = csv(calc.attributes["DW_AT_frame_base"].value)
    return pc, pc + symbol["st_size"], low, frame, ";".join(types), rows


def check(cc, version, x, path):
    src, exe = path / "pairs.c", path / "pairs"
    src.write_text(SOURCE)
    flags = ["-gno-variable-location-views"] if cc == "gcc" else []
    run(
        cc,
        "-O2",
        f"-gdwarf-{version}",
        *flags,
        "-no-pie",
        f"-DINPUT={x}",
        src,
        "-o",
        exe,
    )
    with exe.open("rb") as f:
        pc, end, low, frame, types, rows = inspect(ELFFile(f), cc, version, path)
    regs = snapshot(path, exe, pc)
    expected = {
        "nums": (x, 3),
        "narrow": ((x + 128) % 256 - 128, 3),
        "values": (max(x, 3), x * x),
    }
    cases = []
    for name, (ref, block) in rows.items():
        a, b = expected[name]
        cases.append(f"{name};{a % (1 << 64)};{b};{ref};{csv(block)}")
    run(
        "lean",
        "-DautoImplicit=false",
        "-DwarningAsError=true",
        "--run",
        "tests/dwarf/PiecesCompiler.lean",
        path,
        cc,
        str(version),
        str(pc),
        str(end),
        str(low),
        frame,
        types,
        csv(regs),
        *cases,
    )
    print(f"{cc} DWARF {version} input {x} passed for {', '.join(rows)}")
    return rows["values"][1]


if __name__ == "__main__":
    for compiler in ("gcc", "clang"):
        for dwarf_version in (4, 5):
            got = []
            for input_value in (-17, 240):
                with tempfile.TemporaryDirectory() as tmp:
                    got.append(check(compiler, dwarf_version, input_value, Path(tmp)))
            if got[0] != got[1]:
                raise ValueError("expected the same values expression across inputs")
