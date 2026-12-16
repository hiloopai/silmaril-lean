"""Compare linked CU/file identities with source fixtures, independent of DWARF."""

import hashlib
from pathlib import Path
import subprocess
import tempfile


def run(*args, cwd=None):
    subprocess.run(args, cwd=cwd, check=True)


def client(root, *args):
    run("lean", "-DwarningAsError=true", "--run", "examples/dwarf/Line/Files.lean", root, *args)


def sections(root, image, suffix=""):
    names = subprocess.check_output(["readelf", "-SW", image], text=True).split()
    for key in ("info", "abbrev", "line", "str", "line_str", "str_offsets"):
        target = root / key
        target.unlink(missing_ok=True)
        section = f".debug_{key}{suffix}"
        if section in names:
            run("objcopy", "--dump-section", f"{section}={target}", image, root / "copy")


def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "unit.c").write_text('int main(void) { return 0; }\n#include "extra.h"\n')
        (root / "extra.h").write_text("int extra(int x) { return x + 7; }\n")
        for compiler in ("gcc", "clang"):
            for version in ("4", "5"):
                run(compiler, "-O2", f"-gdwarf-{version}", "unit.c", "-o", "image", cwd=root)
                sections(root, root / "image")
                client(root, compiler, version)
        run("gcc", "-gsplit-dwarf", "-gdwarf-5", "-g3", "-c", "unit.c", cwd=root)
        sections(root, root / "unit.dwo", ".dwo")
        client(root, "dwo")
        client(root, "digest")
        for n in (0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 200):
            expected = hashlib.md5(bytes(range(n)), usedforsecurity=False).digest()
            if (root / str(n)).read_bytes() != expected:
                raise ValueError(f"Wrong MD5 at size {n}")
        print("11 MD5 comparisons passed")


if __name__ == "__main__":
    main()
