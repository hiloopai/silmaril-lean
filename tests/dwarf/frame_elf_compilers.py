"""Validate full leaf extents in freshly linked, relocation-free Linux x86-64 fixtures."""

import os
from pathlib import Path
import re
import subprocess
import tempfile


SOURCE = r"""
__asm__(".text\n.globl probe\nprobe:\ncall leaf\nret\n");
__attribute__((noinline)) long leaf(long arg) {
    volatile long saved = arg;
    return saved;
}
"""


def output(*args):
    return subprocess.check_output(args, text=True, env={**os.environ, "LC_ALL": "C"})


def coordinates(exe):
    header = output("readelf", "-hW", exe)
    if not all(s in header for s in ("ELF64", "little endian", "EXEC (", "X86-64")):
        raise ValueError("expected little-endian x86-64 ET_EXEC")
    if output("readelf", "-rW", exe).strip() != "There are no relocations in this file.":
        raise ValueError("unexpected relocations")
    if output("readelf", "-dW", exe).strip() != "There is no dynamic section in this file.":
        raise ValueError("unexpected dynamic linking")
    sections = output("readelf", "-SW", exe)
    symbols = output("nm", "-S", exe)

    def section(name):
        kind = "(?:PROGBITS|X86_64_UNWIND)" if name == ".eh_frame" else "PROGBITS"
        pattern = rf"\]\s+{re.escape(name)}\s+{kind}\s+(\w+)\s+(\w+)\s+(\w+)\s"
        (fields,) = re.findall(pattern, sections)
        return [int(x, 16) for x in fields]

    (call,) = re.findall(r"^(\w+) T probe$", symbols, re.M)
    ((entry, size),) = re.findall(r"^(\w+) (\w+) T leaf$", symbols, re.M)
    return section(".eh_frame") + section(".text") + [int(x, 16) for x in (call, entry, size)]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / "fixture.c", Path(tmp) / "fixture"
        src.write_text(SOURCE)
        for key in ("GCC", "CLANG"):
            cc = os.environ.get(key, "/usr/bin/" + key.lower())
            print(output(cc, "--version").splitlines()[0], flush=True)
            for opt in ("-O0", "-O2"):
                for fp in ("-fno-omit-frame-pointer", "-fomit-frame-pointer"):
                    subprocess.run(
                        [cc, "-Wall", "-Werror", "-nostdlib", "-no-pie", "-Wl,-e,probe",
                         "-fasynchronous-unwind-tables", opt, fp, src, "-o", exe], check=True)
                    fields = coordinates(exe)
                    subprocess.run(
                        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
                         "tests/dwarf/FrameElfCompiler.lean", exe, *map(str, fields)], check=True)
                    print(f"{opt} {fp} verified {fields[-1]} byte positions and controls", flush=True)


if __name__ == "__main__":
    main()
