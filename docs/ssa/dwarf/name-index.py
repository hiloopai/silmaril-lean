"""Compare indexes from two linked translation units with GNU readelf. Never run the image."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CLANG = os.environ.get("CLANG", "clang")
LLD = os.environ.get("LLD", "ld.lld")


def run(*args):
    return subprocess.check_output(args, text=True, env={**os.environ, "LC_ALL": "C"}, cwd=ROOT)


def test(tmp, cc, version, opt, merge):
    objects = []
    for name in ["alpha", "beta"]:
        src = tmp / (name + ".c")
        obj = src.with_suffix(".o")
        src.write_text(f"int {name}(void) {{ return 42; }}\n")
        run(cc, f"-gdwarf-{version}", "-gpubnames", opt, "-c", src, "-o", obj)
        objects.append(obj)
    image = tmp / "image"
    linker = [LLD, "--debug-names"] if merge else ["ld"]
    run(*linker, "-e", "alpha", *objects, "-o", image)
    sections = ["names"] if version == 5 else ["pubnames", "pubtypes"]
    for s in sections + ["str"]:
        run("objcopy", "--dump-section", f".debug_{s}={tmp / s}", image)
    info = run("readelf", "--debug-dump=info", image)
    cus = re.split(r"Compilation Unit @ offset (0x[\da-f]+|0):", info)
    assert len(cus) == 5
    expected = []
    for i, name in enumerate(["alpha", "beta"]):
        start = int(cus[1 + 2 * i], 16)
        for tag, spelling in [("subprogram", name), ("base_type", "int")]:
            die, = re.findall(r"<1><([\da-f]+)>:.*\(DW_TAG_" + tag + r"\)", cus[2 + 2 * i])
            expected.append(f"{spelling} {start} {int(die, 16) - start}")
    actual = run("lean", "-DwarningAsError=true", "--run", "examples/dwarf/NameIndex.lean",
                 tmp, str(version), "1" if merge else "2").splitlines()
    assert sorted(actual) == sorted(expected), (actual, expected)
    print(Path(cc).name, version, opt, linker[0], "matched", len(expected), "DIEs")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        for opt in ["-O0", "-O2"]:
            for cc, v, merged in [("gcc", 4, False), (CLANG, 4, False),
                                  (CLANG, 5, False), (CLANG, 5, True)]:
                test(Path(d), cc, v, opt, merged)
