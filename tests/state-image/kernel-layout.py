"""Check both Linux v6.12 LP64 thread layouts and selected GCC bitfield units.
Run after building Kernel.Checks. Optional argument: pinned Linux tree.
"""
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

common = runpy.run_path(str(Path(__file__).with_name("linux-layout.py")))
ROOT = common["ROOT"]
HEADERS = {
    "arch/x86/include/asm/desc_defs.h": "e74f7a60e1185f37497f2bf40d5b87d55ab5d667e088cddaa75375e2b2341544",
    "arch/x86/include/asm/fred.h": "dcbf279057116c7e46b0813f804d431761f68b42e1ba725917a6c09e8d79a37e",
    "arch/x86/include/asm/io_bitmap.h": "93baf4d5bb0c35e763d8c3e4769e72bc49e01cd78195880fe8468dbc0806b58b",
    "arch/x86/include/asm/processor.h": "0bf21bf5a8c5d5ba73ad01a3b80ad665a948452da00c3c093725aec3303f705e",
    "arch/x86/include/asm/shstk.h": "d6ad863a17945bdf345129e2ba5185fd0431c57a02c3dd3639682184e5564fec",
    "arch/x86/include/asm/switch_to.h": "a40b30f923d8634ac1c618af6b10dd362e17b82e7072cc81ff1ab2aa3cd5f197",
    "arch/x86/include/asm/fpu/types.h": "6d4584fbeed4ddb914564f36bac4f5d4da9658c8845852d501ad6eed53889bd0",
    "arch/x86/include/asm/ptrace.h": "06fb684678105d2ba00cb8c4adbc4fc49ca6f1c3f71c8bd3bfd816fa01b74f3b",
    "arch/x86/include/uapi/asm/ldt.h": "fe0335d9a95e12a332cd257a65d6d3435aaba4dc51bb698aeabef06bc7db0bd9",
}

PRELUDE = """
#include <stddef.h>
#include <string.h>
#define CONFIG_X86_64 1
#define PAGE_SIZE 4096
#define __aligned(n) __attribute__((aligned(n)))
#define GDT_ENTRY_TLS_ENTRIES 3
#define HBP_NUM 4
#define IO_BITMAP_LONGS 1024
typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned short u16;
typedef unsigned char u8;
typedef struct { int refs; } refcount_t;
_Static_assert(sizeof(long) == 8 && sizeof(void *) == 8, "LP64");
"""

STRUCTS = {
    "fred_cs": None, "fred_ss": None, "pt_regs": None,
    "fred_info": "fredInfo", "fred_frame": "fredFrame",
    "inactive_task_frame": "inactive", "fork_frame": "forkFrame",
    "thread_shstk": "shstk", "io_bitmap": "ioBitmap",
    "user_desc": "userDesc", "desc_struct": "descriptor",
    "fregs_state": None, "fxregs_state": None, "swregs_state": None,
    "xstate_header": None, "xregs_state": None, "fpregs_state": None,
    "fpstate": "(fpstate 4096)", "fpu_state_perm": "permission",
    "fpu_state_config": "fpuConfig", "fpu": "(fpu 4096)",
    "thread_struct": "(thread .SHADOW 4096)",
}

# offsetof is unavailable on bitfields. Check representative values in the
# compiled C objects. Avoid depending on the contents of padding bits.
BITFIELDS = """
int main(void) {
    struct desc_struct d = { .base0=0x5678, .base1=0x34, .base2=0x12,
        .limit0=0xbcde, .limit1=0xa, .type=3, .s=1, .dpl=3, .p=1, .avl=1, .g=1 };
    u64 word;
    memcpy(&word, &d, sizeof(word));
    if (word != PACKED_VALUE) return 1;
    struct user_desc u = { .lm=1, .contents=2, .seg_32bit=1 };
    if (((u8 *)&u)[12] != 0x85) return 2;
    struct fpstate f = { .in_use=1, .is_guest=1 };
    if ((((u8 *)&f)[32] & 15) != 10) return 3;
    struct thread_struct t = { .iopl_warn=1 };
    if (!(((u8 *)&t)[144] & 1)) return 4;
    return 0;
}
"""


def check(tmp, headers, shadow):
    c = [PRELUDE]
    if shadow == "enabled":
        c.append("#define CONFIG_X86_USER_SHADOW_STACK 1")
    for name in STRUCTS:
        if name == "fpregs_state":
            union, = re.findall(r"^union fpregs_state \{.*?^\};", headers, re.M | re.S)
            c.append(union)
        else:
            c.append(common["declaration"](headers, name))
    lean = [f"module\nimport {ROOT}.Kernel.Codec\nmeta import {ROOT}.Kernel.Codec",
            f"open {ROOT} {ROOT}.Kernel", """
def emit (name : String) (l : Layout) : IO Unit := do
  IO.println s!"{name} @ {l.alignment} {l.size}"
  for (off, f) in l.spans do
    IO.println s!"{name} {f.name} {off} {f.size}"
#eval IO.println (pack 0x12345678 0xabcde 0xf3 9).bits.toNat
"""]
    lean += [f'#eval emit "{name}" {l.replace("SHADOW", shadow)}'
             for name, l in STRUCTS.items() if l]
    file = tmp / "Offsets.lean"
    file.write_text("\n".join(lean))
    value, *rows = subprocess.check_output(["lake", "env", "lean", str(file)], text=True).splitlines()
    count = 0
    for row in rows:
        name, field, offset, size = row.split()
        ty = f"struct {name}"
        if field in ("_warn", "_flags", "_access", "_pad", "_gap"):
            continue
        if field == "@":
            lhs, rhs = f"_Alignof({ty})", f"sizeof({ty})"
        else:
            lhs, rhs = f"offsetof({ty}, {field})", f"sizeof((({ty}*)0)->{field})"
        c.append(f'_Static_assert({lhs} == {offset} && {rhs} == {size}, "{name}.{field}");')
        count += 1
    c.append(BITFIELDS.replace("PACKED_VALUE", f"{int(value)}ULL"))
    exe = tmp / "fixture"
    subprocess.run(["gcc", "-m64", "-std=gnu11", "-Werror", "-xc", "-", "-o", exe],
                   input="\n".join(c), text=True, check=True)
    subprocess.run([exe], check=True)
    print(f"SHSTK {shadow}: {count} record/field checks and bitfield fixture passed")


if __name__ == "__main__":
    sources = "\n".join(common["source"](k, v) for k, v in HEADERS.items())
    with tempfile.TemporaryDirectory() as directory:
        for config in ("disabled", "enabled"):
            check(Path(directory), sources, config)
