"""Compare Lean layouts with GCC's LP64 layout of pinned Linux declarations.
Run from the project root, after building the relevant Lean modules.
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import urllib.request

REV = "adc218676eef25575469234709c2d87185ca223a"
ROOT = "Silmaril.Machine.ArchFragment.X86.StateImage"
HEADERS = {
    "arch/x86/include/asm/user.h": "cc58e10aec81cf75a69c3584b8383d7e797a862c0acb32c852db993ac17e6bc6",
    "arch/x86/include/uapi/asm/elf.h": "a2ec0e58278aeac9ae298635ded4a72cd36a6f27f77bbcfc9a5b4ceeef0bd602",
    "arch/x86/include/asm/fpu/types.h": "6d4584fbeed4ddb914564f36bac4f5d4da9658c8845852d501ad6eed53889bd0",
    "arch/x86/include/asm/ptrace.h": "06fb684678105d2ba00cb8c4adbc4fc49ca6f1c3f71c8bd3bfd816fa01b74f3b",
    "arch/x86/include/asm/user_64.h": "adbcd49103f151d32046e17222b8eafc30777ad34bfa1699063f3f12d175b025",
    "arch/x86/include/asm/sigframe.h": "87782137c0da2badee708fff00dd3dd746778dfd31cb1270442bac2ddebdb99f",
    "arch/x86/include/uapi/asm/sigcontext.h": "84e2cf444ec6a539a4bc0b46717775cb1fd1f591301b7469ba143e56f43afc0c",
    "arch/x86/include/uapi/asm/signal.h": "171b0432693e710fb10e0da7c4dfbd7037b632ca645a11fb3030b15a49809586",
    "include/linux/elfcore.h": "a94341c54a2524fa800eaf2959de7089bd7594f04bcb566829e75540f0ae1821",
    "include/uapi/asm-generic/ucontext.h": "6d69ae18801e22b5642bdc9ed3ec44ba4f8e858fd298fdaa07693c58e5d49cbf",
}

# The surrounding translation unit is deliberately small. These are the
# assumed native typedefs and opaque objects, not host libc headers.
PRELUDE = """
#include <stddef.h>
_Static_assert(sizeof(long) == 8 && sizeof(void *) == 8, "LP64");
#define __user
#define __packed __attribute__((packed))
#define _fpstate _fpstate_64
#define USER_XSTATE_FX_SW_WORDS 6
typedef unsigned char u8;
#define sigcontext sigcontext_64
typedef unsigned long long __u64, u64;
typedef unsigned int __u32, u32;
typedef unsigned short __u16, u16;
typedef unsigned long __kernel_size_t, sigset_t;
typedef struct sigaltstack stack_t;
typedef int pid_t;
typedef unsigned long elf_gregset_t[27];
struct __kernel_old_timeval { long sec, usec; };
struct siginfo { unsigned long opaque[16]; };
"""

# Dependency order. Only pt_regs has two definitions, i386 first.
STRUCTS = {
    "fred_cs": None, "fred_ss": None, "pt_regs": "ptRegs",
    "user_regs_struct": "userRegs", "user_i387_struct": "FPU.userI387", "user": "user",
    "fregs_state": "FPU.fregs", "fxregs_state": "FPU.fxregs",
    "_fpx_sw_bytes": "XSave.swBytes", "_fpstate_64": "FPU.fpstate64",
    "xstate_header": "XSave.header", "xregs_state": "XSave.xregsPrefix",
    "x86_xfeat_component": "XSave.layoutRecord",
    "user_ymmh_regs": None, "user_xstate_header": "XSave.userHeader",
    "user_xstateregs": "XSave.userXstate", "_header": "XSave.userHeader",
    "_ymmh_state": None, "_xstate": "XSave.signalXstate",
    "reg_128_bit": None, "reg_256_bit": None, "reg_512_bit": None, "reg_1024_byte": None,
    "ymmh_struct": "XSave.ymmHigh", "avx_512_opmask_state": "XSave.opmasks",
    "avx_512_zmm_uppers_state": "XSave.zmmHigh", "avx_512_hi16_state": "XSave.high16",
    "mpx_bndreg": None, "mpx_bndreg_state": "XSave.bounds",
    "mpx_bndcsr": None, "mpx_bndcsr_state": "XSave.boundsControl",
    "pkru_state": "XSave.pkruLayout", "cet_user_state": "XSave.cetUser",
    "xtile_cfg": "XSave.tileConfig", "xtile_data": "XSave.tile",
    "sigaltstack": "altStack", "sigcontext_64": "sigcontext",
    "ucontext": "ucontext", "rt_sigframe": "rtSigframe",
    "elf_siginfo": None, "elf_prstatus_common": "statusCommon", "elf_prstatus": "prstatus",
}


def source(name, digest):
    if len(sys.argv) > 1:
        data = (Path(sys.argv[1]) / name).read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/torvalds/linux/{REV}/{name}"
        with urllib.request.urlopen(url, timeout=30) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Wrong header: {name}")
    return data.decode()


def declaration(headers, name):
    # These pinned declarations end with a brace in column zero.
    matches = re.findall(rf"\bstruct {name}\s*\{{.*?^\}}[^;]*;", headers, re.M | re.S)
    if len(matches) != (2 if name == "pt_regs" else 1):
        raise ValueError(f"Ambiguous or missing declaration: {name}")
    return matches[-1].replace("} stack_t;", "};")


def check(tmp):
    headers = "\n".join(source(k, v) for k, v in HEADERS.items())
    c = [PRELUDE] + [declaration(headers, name) for name in STRUCTS]
    c.append('_Static_assert(offsetof(struct xregs_state, extended_state_area) == 576, "xregs");')
    lean = ["module"]
    for family in ("Linux", "FPU", "XSave"):
        lean.extend([f"import {ROOT}.{family}.Defs", f"meta import {ROOT}.{family}.Defs"])
    lean += [f"open {ROOT} {ROOT}.Linux", """
def emit (name : String) (l : Layout) : IO Unit := do
  IO.println s!"{name} @ {l.alignment} {l.size}"
  for (off, f) in l.spans do
    IO.println s!"{name} {f.name} {off} {f.size}"
"""]
    lean += [f'#eval emit "{name}" {l}' for name, l in STRUCTS.items() if l]
    file = tmp / "Offsets.lean"
    file.write_text("\n".join(lean))
    rows = subprocess.check_output(["lake", "env", "lean", str(file)], text=True).splitlines()
    count = 0
    for row in rows:
        name, field, offset, size = row.split()
        ty = f"struct {name}"
        if field in ("_gap", "_tail"):
            continue  # implicit padding, checked via adjacent offsets and sizeof
        if field == "@":
            lhs, rhs = f"_Alignof({ty})", f"sizeof({ty})"
        else:
            lhs, rhs = f"offsetof({ty}, {field})", f"sizeof((({ty}*)0)->{field})"
        c.append(f'_Static_assert({lhs} == {offset} && {rhs} == {size}, "{name}.{field}");')
        count += 1
    if count == 0:
        raise ValueError("No Lean layouts")
    subprocess.run(["gcc", "-m64", "-std=gnu11", "-Werror", "-fsyntax-only", "-xc", "-"],
                   input="\n".join(c), text=True, check=True)
    print(f"{count} field or record checks passed against Linux {REV}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
