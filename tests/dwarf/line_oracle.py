"""Compare the complete line matrix for linked ELF fixtures with LLVM."""

import os
from pathlib import Path
import subprocess
import tempfile


SOURCE = """static inline int add(int x) {
  return 2 * x + 1;
}

int main(int argc, char **argv) {
  int y = add(argc);
  if (argc > 2) y += argv[1][0];
  return y;
}
"""


def expected_rows(dump):
    if "OpIndex" not in dump:
        raise ValueError("expected llvm-dwarfdump with OpIndex column")
    for line in dump.splitlines():
        if not line.startswith("0x"):
            continue
        address, *fields = line.split()
        address = str(int(address, 16))
        if "end_sequence" in fields:
            yield [address, "end_sequence"]
        else:
            yield [address, *fields[:6], *sorted(fields[6:])]


def compare(root, cc, version, opt):
    image = root / "image"
    subprocess.run(
        [cc, f"-O{opt}", f"-gdwarf-{version}", "unit.c", "-o", image],
        cwd=root, check=True,
    )
    paths = [root / name for name in ("debug_line", "debug_line_str", "debug_str")]
    for path in paths:
        path.write_bytes(b"")
        if version == 4 and path.name == "debug_line_str":
            continue
        subprocess.run(
            ["objcopy", "--dump-section", f".{path.name}={path}", image, root / "copy"],
            check=True,
        )
    tool = os.environ.get("DWARFDUMP", "llvm-dwarfdump")
    dump = subprocess.check_output([tool, "--debug-line", image], text=True)
    expected = list(expected_rows(dump))
    result = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", "examples/dwarf/Line.lean", *paths],
        text=True,
    )
    actual = [line.split() for line in result.splitlines()]
    for row in actual:
        row[7:] = sorted(row[7:])
    if not expected or actual != expected:
        raise ValueError(f"{cc} DWARF {version} -O{opt}\nLLVM {expected}\nLean {actual}")
    print(f"{cc} DWARF {version} -O{opt} matched {len(actual)} rows")


def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "unit.c").write_text(SOURCE)
        for cc in ("gcc", "clang"):
            for version in (4, 5):
                for opt in (0, 2):
                    compare(root, cc, version, opt)


if __name__ == "__main__":
    main()
