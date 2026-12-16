#!/usr/bin/env bash
# Linux, x86-64 SysV. Run from the repository root under lake env.
set -euo pipefail
export LC_ALL=C
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/frame.c" <<'C'
#include <stdio.h>

volatile unsigned long observation[10];
extern void caller(void);

/* Record the expected CFA, frame pointer and return address before CALL.
   Align the stack at the call site. Supply no unwind directives. */
__asm__(
    ".text\n"
    ".globl caller\n"
    "caller:\n"
    "subq $8, %rsp\n"
    "movq %rsp, observation(%rip)\n"
    "movq %rbp, observation+8(%rip)\n"
    "leaq 1f(%rip), %rax\n"
    "movq %rax, observation+16(%rip)\n"
    "leaq 2f(%rip), %rax\n"
    "movq %rax, observation+64(%rip)\n"
    "leaq callee(%rip), %rax\n"
    "movq %rax, observation+72(%rip)\n"
    "2: call callee\n"
    "1: addq $8, %rsp\n"
    "ret\n"
);

/* The compiler emits the prologue and CFI. Read the exact PC, current
   registers and two stack words directly, without consulting debug data. */
__attribute__((noinline)) void callee(void) {
    volatile unsigned long local = 1;
    __asm__ volatile (
        "0: leaq 0b(%%rip), %%rax\n"
        "movq %%rax, observation+24(%%rip)\n"
        "movq %%rsp, observation+32(%%rip)\n"
        "movq %%rbp, observation+40(%%rip)\n"
        "movq (%%rbp), %%rax\n"
        "movq %%rax, observation+48(%%rip)\n"
        "movq 8(%%rbp), %%rax\n"
        "movq %%rax, observation+56(%%rip)\n"
        : : : "rax", "memory"
    );
    (void)local;
}

int main(void) {
    caller();
    for (unsigned i = 0; i < 10; i++) printf("%lu\n", observation[i]);
    return 0;
}
C

# Use the system compilers. The clang bundled with Lean targets Lean's
# toolchain and need not include the system headers or C runtime.
for cc in "${GCC:-/usr/bin/gcc}" "${CLANG:-/usr/bin/clang}"; do
    "$cc" --version | sed -n '1p'
    for v in 4 5; do
        for opt in 0 2; do
            "$cc" -Wall -Werror "-gdwarf-$v" "-O$opt" -no-pie \
                -fno-omit-frame-pointer -fno-unwind-tables -fno-asynchronous-unwind-tables \
                -o "$tmp/fixture" "$tmp/frame.c"
            rm -f "$tmp/section"
            objcopy --dump-section ".debug_frame=$tmp/section" "$tmp/fixture" "$tmp/copy"
            test -s "$tmp/section"
            "$tmp/fixture" > "$tmp/sample"
            lean -DautoImplicit=false -DwarningAsError=true --run tests/dwarf/FrameCompiler.lean \
                "$tmp/section" "$tmp/sample"
            echo "DWARF $v -O$opt call, unwind and negative controls passed"
        done
    done
done
