"""Compare indexes with readelf and llvm-dwarfdump. Never run the image."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CLANG = os.environ.get("CLANG", "clang")
LLD = os.environ.get("LLD", "ld.lld")
DUMP = os.environ.get("DWARFDUMP", "llvm-dwarfdump")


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
    for s in sections + ["info", "abbrev", "str"] + (["str_offsets"] if version == 5 else []):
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


def type_units(tmp, opt, split):
    tmp.mkdir()
    src = tmp / "types.cc"
    src.write_text("namespace Demo { struct Pair { int a, b; }; "
                   "int sum(Pair p) { return p.a + p.b; } }\n")
    obj = tmp / "types.o"
    image = tmp / "image"
    flags = ["-gsplit-dwarf"] if split else []
    linkage = "_ZN4Demo3sumENS_4PairE"
    run(CLANG, "-gdwarf-5", "-gpubnames", "-fdebug-types-section", *flags,
        opt, "-c", src, "-o", obj)
    run("ld", "-e", linkage, obj, "-o", image)
    sections = ["info", "abbrev", "str", "str_offsets"]
    for s in sections + ["names"]:
        run("objcopy", "--dump-section", f".debug_{s}={tmp / s}", image)
    if split:
        (tmp / "dwo").mkdir()
        image = obj.with_suffix(".dwo")
        for s in sections:
            run("objcopy", "--dump-section", f".debug_{s}.dwo={tmp / 'dwo' / s}", image)
    units = re.split(r"(0x[\da-f]+): (Type|Compile) Unit: ", run(DUMP, "--debug-info", image))
    assert len(units) == 7 and {units[2], units[5]} == {"Type", "Compile"}
    expected = []
    for i in [1, 4]:
        start = int(units[i], 16)
        tags = [("namespace", "Demo"), ("base_type", "int")]
        if units[i + 1] == "Type":
            tags += [("structure_type", "Pair")]
        else:
            tags += [("subprogram", "sum"), ("subprogram", linkage)]
        for tag, name in tags:
            pos, = re.findall(r"(0x[\da-f]+): +DW_TAG_" + tag + r"\b", units[i + 2])
            expected.append(f"{name} {start} {int(pos, 16) - start}")
    actual = run("lean", "-DwarningAsError=true", "--run", "examples/dwarf/NameIndex.lean",
                 tmp, "5", "1").splitlines()
    assert sorted(actual) == sorted(expected), (actual, expected)
    print(Path(CLANG).name, 5, opt, "foreign TU" if split else "local TU",
          "matched", len(expected), "index entries")


def folded_collision(tmp):
    tmp.mkdir()
    src = tmp / "greek.c"
    src.write_text("int Σ(void) { return 1; }\nint σ(void) { return 2; }\n", encoding="utf-8")
    obj = tmp / "greek.o"
    image = tmp / "image"
    run(CLANG, "-gdwarf-5", "-gpubnames", "-c", src, "-o", obj)
    run("ld", "-e", "Σ", obj, "-o", image)
    for s in ["names", "info", "abbrev", "str", "str_offsets"]:
        run("objcopy", "--dump-section", f".debug_{s}={tmp / s}", image)
    names = run(DUMP, "--debug-names", image)
    assert names.lower().count("hash: 0x598577") == 2
    actual = run("lean", "-DwarningAsError=true", "--run", "examples/dwarf/NameIndex.lean",
                 tmp, "5", "1").splitlines()
    assert sorted(s.split()[0] for s in actual) == ["int", "Σ", "σ"]
    print("Clang retained distinct Greek spellings under the same hash.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        for opt in ["-O0", "-O2"]:
            for cc, v, merged in [("gcc", 4, False), (CLANG, 4, False),
                                  (CLANG, 5, False), (CLANG, 5, True)]:
                test(Path(d), cc, v, opt, merged)
            for split in [False, True]:
                type_units(Path(d) / f"{opt}-{split}", opt, split)
        folded_collision(Path(d) / "greek")
