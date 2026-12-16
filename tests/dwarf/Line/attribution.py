"""Check independent coordinates and one labeled instruction in the second CU."""

from pathlib import Path
import subprocess
import tempfile

from files import run, sections


def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "before.c").write_text("int before(void) { return 0; }\n")
        (root / "main.c").write_text(
            '/* Force an inline instance. */\n#include "step.h"\nint main(int argc, char **argv) {\n'
            "  return step(argc);\n}\n"
        )
        (root / "step.h").write_text(
            "static inline __attribute__((always_inline)) int step(int x) {\n"
            '  __asm__ volatile(".globl line_probe\\nline_probe: nop" : "+r"(x));\n'
            "  return x + 1;\n}\n"
        )
        for cc in ("gcc", "clang"):
            for version in ("4", "5"):
                flags = ["-gstrict-dwarf"] if cc == "gcc" else []
                run(cc, "-O2", f"-gdwarf-{version}", *flags, "-c", "before.c", "main.c", cwd=root)
                run(cc, "before.o", "main.o", "-o", "image", cwd=root)
                sections(root, root / "image")
                symbols = subprocess.check_output(["nm", root / "image"], text=True)
                [address] = [int(s.split()[0], 16) for s in symbols.splitlines()
                             if s.endswith(" line_probe")]
                run("lean", "-DwarningAsError=true", "--run", "examples/dwarf/Line/Attribution.lean",
                    root, cc, version, str(address))


if __name__ == "__main__":
    main()
