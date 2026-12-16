"""Inspect mixed DWARF 4/5 little-endian ELF fixtures. Never run a linked image."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def run(*args):
    return subprocess.check_output(args, text=True, env={**os.environ, "LC_ALL": "C"})


def test(tmp, compiler, flags, width, opt):
    objects = []
    for v in [4, 5]:
        source = tmp / f"unit{v}.c"
        source.write_text(f"int a{v}(void) {{ return {v}; }} int b{v}(void) {{ return 7; }}\n")
        obj = source.with_suffix(".o")
        run(compiler, f"-gdwarf-{v}", f"-gdwarf{width}", "-ffunction-sections", opt,
            *flags, "-c", source, "-o", obj)
        objects.append(obj)
    image = tmp / "image"
    run("ld", "-e", "a4", *objects, "-o", image)
    for section in ["info", "abbrev", "aranges"]:
        run("objcopy", "--dump-section", f".debug_{section}={tmp / section}", image)
    info = run("readelf", "--debug-dump=info", image)
    units = re.findall(r"Compilation Unit @ offset (0x[0-9a-f]+|0):", info)
    assert len(units) == 2 and re.findall(r"Version:\s+(\d+)", info) == ["4", "5"]
    symbols = run("nm", "-S", image)
    args = []
    for v, unit in zip([4, 5], units):
        args.append(str(int(unit, 16)))
        for name in [f"a{v}", f"b{v}"]:
            row, = re.findall(r"^([\da-f]+) ([\da-f]+) T " + name + r"$", symbols, re.M)
            args.extend(str(int(field, 16)) for field in row)
    run("lean", "-DwarningAsError=true", "--run", ROOT / "examples/dwarf/Aranges.lean",
        tmp, str(width), *args)
    print(Path(compiler).name, width, opt, "matched two CUs and four symbol extents")


if __name__ == "__main__":
    clang = os.environ.get("CLANG", "clang")
    for compiler, flags in [("gcc", []), (clang, ["-gdwarf-aranges"])]:
        for width in [32, 64]:
            for opt in ["-O0", "-O2"]:
                with tempfile.TemporaryDirectory() as directory:
                    test(Path(directory), compiler, flags, width, opt)
