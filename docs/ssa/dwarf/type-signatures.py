"""LP64 example from the DWARF type-signatures guide. Run from the repository root."""

import hashlib
from pathlib import Path
import subprocess
import tempfile

PAIR = """
struct Item { unsigned n; unsigned m; struct Item *next; };
struct Root { struct Item value; struct Item other; };
struct Root r;
int main(void) { return r.value.n; }
"""


def name(s):
    return bytes([65, 3, 8]) + s.encode() + bytes([0])


def number(attr, value):
    assert 0 <= value < 64
    return bytes([65, attr, 13, value])


def record(label, size):
    return bytes([68, 19]) + name(label) + number(11, size)


def field(label, attrs, ty):
    return bytes([68, 13]) + name(label) + attrs + ty + bytes([0])


def pointer(label):
    return b"TI" + bytes([68, 15]) + number(11, 8) + b"NIE" + label.encode() + bytes(2)


UINT = b"TID$" + name("unsigned int") + number(11, 4) + number(62, 7) + bytes([0])


def item(index):
    return (record("Item", 16)
            + field("n", number(56, 0), UINT)
            + field("m", number(56, 4), b"RI" + bytes([index]))
            + field("next", number(56, 8), pointer("Item")) + bytes([0]))


def node(version, omit_offsets=False):
    def attrs(start, width):
        if version == 4:
            return (number(12, 32 - start - width) + number(13, width)
                    + number(11, 4) + number(56, 0))
        return number(13, width) + (b"" if omit_offsets else number(107, start))

    return (record("Node", 16)
            + field("kind", attrs(0, 3), UINT)
            + field("flags", attrs(3, 5), b"RI" + bytes([2]))
            + field("next", number(56, 8), pointer("Node")) + bytes([0]))


def run(*args):
    subprocess.run(args, check=True)


def check(folder, source, version, width, mode):
    d = folder / f"{mode}-{version}-{width}"
    d.mkdir()
    print(d.name, flush=True)
    image = d / "probe"
    run("gcc", "-O0", f"-gdwarf-{version}", f"-gdwarf{width}",
        "-fdebug-types-section", source, "-o", image)
    run(image)
    keys = ["info", "abbrev", "str"] + (["types"] if version == 4 else [])
    for key in keys:
        s = ".debug_" + key
        run("objcopy", "--dump-section", f"{s}={d / s}", image, d / "copy")
    root = (record("Root", 32) + field("value", number(56, 0), b"TI" + item(3))
            + field("other", number(56, 16), b"RI" + bytes([2])) + bytes([0]))
    for label, data in (("Item", item(2)), ("Root", root), ("Node", node(version))):
        (d / (label + ".flat")).write_bytes(data)
        (d / (label + ".md5")).write_bytes(hashlib.md5(data).digest())
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", "examples/dwarf/TypeSignatures.lean", d, mode)


def main():
    assert hashlib.md5(node(5, True)).digest()[8:][::-1].hex() == "19803581cc706365"
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        source = folder / "pair.c"
        source.write_text(PAIR)
        for version in (4, 5):
            for width in (32, 64):
                check(folder, source, version, width, "pair")
            check(folder, "docs/ssa/dwarf/types.c", version, 32, "bits")


if __name__ == "__main__":
    main()
