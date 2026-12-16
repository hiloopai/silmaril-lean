"""Linux x86-64 GCC/Clang smoke test. Run under lake env from the repository root."""

import os
from pathlib import Path
import re
import subprocess
import tempfile


SOURCE = """
volatile int saved = 33;
__attribute__((noinline)) int calc(int x) {
  int y = x + 9;
  saved = y;
#ifdef PACKED_GCC
  asm volatile ("" : "+a"(y));
#endif
  return x * y;
}
int main(void) { return calc(saved); }
"""


def run(*args):
    return subprocess.check_output(args, text=True, env={**os.environ, "LC_ALL": "C"})


def field(info, name, suffix=""):
    match = re.search(rf"DW_AT_{name}\s*:\s*(.*?)\s*{suffix}$", info, re.MULTILINE)
    if not match:
        raise ValueError(f"fixture missing DW_AT_{name}")
    return match[1]


def reference(info, name, base, suffix=""):
    text = field(info, name, suffix)
    index = re.match(r"\(index: (.*?)\)", text)
    if index:
        return str(int(field(info, base).split()[0], 0)), str(int(index[1], 0))
    return str(int(text, 0)), "-"


def snapshot(path, exe, pc):
    stripped = path / "stripped"
    run("objcopy", "--strip-debug", exe, stripped)
    # x86-64 psABI DWARF numbering. Read every GPR independently of the
    # reported location, and never ask the debugger to evaluate a variable.
    regs = ["rax", "rdx", "rcx", "rbx", "rsi", "rdi", "rbp", "rsp"]
    regs.extend(f"r{i}" for i in range(8, 16))
    names = ", ".join(f"${r}" for r in ["rip", *regs])
    fmt = " ".join(["%llu"] * 17)
    report = run(
        "gdb",
        "-nx",
        "--batch",
        "-ex",
        "set disable-randomization off",
        "-ex",
        f"break *{pc:#x}",
        "-ex",
        "run",
        "-ex",
        f'printf "SNAPSHOT {fmt}\\n", {names}',
        stripped,
    )
    words = next(
        line.split()[1:] for line in report.splitlines() if line.startswith("SNAPSHOT ")
    )
    if len(words) != 17 or int(words[0]) != pc:
        raise ValueError("no machine snapshot at the requested PC")
    return words[1:]


def check(cc, version, path, packed=False):
    exe = path / "example"
    src = path / "example.c"
    src.write_text(SOURCE)
    run(
        cc,
        f"-gdwarf-{version}",
        "-O2",
        *(
            ["-DPACKED_GCC", "-gno-variable-location-views"]
            if packed and cc == "gcc"
            else []
        ),
        "-ffunction-sections",
        "-no-pie",
        src,
        "-o",
        exe,
    )
    info = run("readelf", "-wi", exe)
    if int(field(info, "low_pc"), 0) != 0:
        raise ValueError("fixture expects a zero CU base")
    ranges = reference(info, "ranges", "rnglists_base")
    dies = re.split(r"^ +<\d+><[0-9a-f]+>:", info, flags=re.MULTILINE)
    listed = [
        die for die in dies if re.search(r"DW_AT_location .*\(location list\)", die)
    ]
    if len(listed) != 1 or field(listed[0], "name").split()[-1] != "y":
        raise ValueError("expected a single list describing y")
    loc = reference(info, "location", "loclists_base", r"\(location list\)")
    sections = (
        {"ranges": "ranges", "locations": "loc"}
        if version == 4
        else {"ranges": "rnglists", "locations": "loclists"}
    )
    addr = "-"
    if "DW_AT_addr_base" in info:
        addr = str(int(field(info, "addr_base"), 0))
        sections["addr"] = "addr"
    for key, name in sections.items():
        run(
            "objcopy",
            "--dump-section",
            f".debug_{name}={path / key}",
            exe,
            path / "copy",
        )
    row = re.search(
        r"([0-9a-f]{16})\s+([0-9a-f]{16})\s+\(DW_OP_reg(\d+) ",
        run("readelf", "-wo", exe),
    )
    if not row:
        raise ValueError("fixture has no register row")
    scope = []
    symbols = run("nm", "-S", exe)
    for symbol in ("calc", "main"):
        item = re.search(
            rf"^([0-9a-f]+) ([0-9a-f]+) T {symbol}$", symbols, re.MULTILINE
        )
        if not item:
            raise ValueError(f"fixture missing function symbol {symbol}")
        low = int(item[1], 16)
        scope.extend((str(low), str(low + int(item[2], 16))))
    if packed:
        frames = [
            die
            for die in dies
            if "DW_AT_frame_base" in die and field(die, "name").split()[-1] == "calc"
        ]
        (calc,) = frames
        frame = re.match(r"1 byte block: ([0-9a-f]+) ", field(calc, "frame_base"))
        if not frame:
            raise ValueError("expected a single frame opcode")
        # At the selected PC this fixture has executed a single lea without
        # changing rsp. Check the machine bytes before assuming CFA = rsp + 8.
        if int(row[1], 16) != int(scope[0]) + 3:
            raise ValueError("unexpected snapshot PC")
        code = run("objdump", "-d", "--disassemble=calc", exe)
        if not re.search(r"<calc>:\s+[0-9a-f]+:\s+8d 47 09\s+lea\s", code):
            raise ValueError("unexpected function prologue")
        (path / "frame").write_bytes(bytes([int(frame[1], 16)]))
        (path / "compiler").write_text(cc)
    registers = snapshot(path, exe, int(row[1], 16))
    run(
        "lean",
        "-DwarningAsError=true",
        "--run",
        "tests/dwarf/LocationCompiler.lean",
        *(["--packed"] if packed else []),
        path,
        str(version),
        addr,
        *ranges,
        *loc,
        str(int(row[1], 16)),
        str(int(row[2], 16)),
        row[3],
        *scope,
        *registers,
    )
    print(f"{cc} DWARF {version} packed={packed} passed")


if __name__ == "__main__":
    for compiler in ("gcc", "clang"):
        for dwarf in (4, 5):
            with tempfile.TemporaryDirectory() as tmp:
                check(compiler, dwarf, Path(tmp))
                check(compiler, dwarf, Path(tmp), packed=True)
