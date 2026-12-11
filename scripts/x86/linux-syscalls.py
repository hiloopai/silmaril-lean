#!/usr/bin/env python3
"""Extract register ABI facts from the official Linux v6.18 release tarball."""
import argparse
from collections import defaultdict
import hashlib
from pathlib import Path
import re
import tarfile

SHA256 = "9106a4605da9e31ff17659d958782b815f9591ab308d03b0ee21aad6c7dced4b"
OUTPUT = Path(__file__).resolve().parents[2] / "Silmaril/X86/ABI/Linux/Catalogue.lean"
TABLES = {f"arch/x86/entry/syscalls/syscall_{bits}.tbl": bits for bits in (32, 64)}
MODES = {"64": ["Native"], "x32": ["X32"], "common": ["Native", "X32"], "i386": ["I386"]}
MACRO = re.compile(r"^(COMPAT_)?SYSCALL(32)?_DEFINE([0-6])\s*\(([^)]*)\)", re.M)


def read_archive(path):
    with path.open("rb") as src:
        if hashlib.file_digest(src, "sha256").hexdigest() != SHA256:
            raise ValueError("wrong archive: expected linux-6.18.tar.xz")
    tables = {}
    declarations = defaultdict(list)
    with tarfile.open(path, "r|xz") as archive:
        for member in archive:
            file = member.name.removeprefix("linux-6.18/")
            if file in TABLES:
                tables[TABLES[file]] = archive.extractfile(member).read().decode()
            if not file.endswith(".c") or not member.isfile():
                continue
            if file.startswith("arch/") and not file.startswith("arch/x86/"):
                continue
            if file.startswith("arch/x86/um/") or file in ("mm/nommu.c", "kernel/time/posix-stubs.c"):
                continue
            data = archive.extractfile(member).read()
            if b"SYSCALL" not in data:
                continue
            src = data.decode("latin-1")
            # SC_ARG64 in include/linux/syscalls.h, little endian.
            src = re.sub(r"SC_ARG64\((\w+)\)", r"u32, \1_lo, u32, \1_hi", src)
            for m in MACRO.finditer(src):
                compat, ia32, count, body = m.groups()
                name, *args = [" ".join(x.split()) for x in body.split(",")]
                symbol = ("compat_" if compat or ia32 else "") + "sys_" + name
                # x86-64 selects the default clone order and OLD_SIGSUSPEND3.
                if symbol == "sys_clone" and args[1::2] != [
                        "clone_flags", "newsp", "parent_tidptr", "child_tidptr", "tls"]:
                    continue
                if symbol == "sys_sigsuspend" and count != "3":
                    continue
                loc = f"{file}:{src.count(chr(10), 0, m.start()) + 1}"
                declarations[symbol].append((loc, int(count), args))
    return tables, declarations


def rows(tables):
    for bits in (64, 32):
        for row in tables[bits].splitlines():
            if not row.strip() or row.startswith("#"):
                continue
            nr, abi, name, *extra = row.split()
            symbol = extra[0] if extra else ""
            if bits == 32 and len(extra) >= 2 and extra[1] != "-":
                symbol = extra[1]
            flow = "ordinary"
            if "noreturn" in extra:
                flow = "exits"
            elif name in ("execve", "execveat"):
                flow = "replacesImage"
            elif name in ("sigreturn", "rt_sigreturn"):
                flow = "restoresContext"
            for mode in MODES[abi]:
                yield mode, int(nr), name, symbol, flow


def wire(ctype):
    t = ctype.removeprefix("const ")
    if "*" in t or t in ("cap_user_header_t", "cap_user_data_t", "__sighandler_t"):
        return "pointer"
    if t == "compat_uptr_t":
        return "pointer32"
    if t in ("umode_t", "compat_mode_t", "old_uid_t", "old_gid_t"):
        return "u16"
    if t in ("unsigned", "unsigned int", "u32", "__u32", "gid_t", "uid_t", "qid_t",
             "compat_size_t", "compat_ulong_t", "compat_aio_context_t", "enum landlock_rule_type"):
        return "u32"
    if t in ("int", "__s32", "pid_t", "key_t", "key_serial_t", "mqd_t", "rwf_t",
             "clockid_t", "timer_t", "compat_off_t", "compat_ssize_t", "compat_pid_t", "compat_long_t"):
        return "s32"
    if t in ("unsigned long", "size_t", "aio_context_t", "old_sigset_t", "__u64"):
        return "ulong"
    if t in ("long", "off_t", "loff_t"):
        return "slong"
    raise ValueError(f"unclassified type {ctype}")


RESULTS = {
    "address": "mmap mmap2 brk mremap shmat map_shadow_stack",
    "offset": "lseek",
    "processId": "clone clone3 fork vfork getpid getppid gettid wait4 waitpid setsid getpgrp",
    "count": """read write readv writev pread64 pwrite64 preadv pwritev preadv2 pwritev2
        getrandom readlink readlinkat getcwd sendfile sendfile64 sendto recvfrom sendmsg recvmsg
        sendmmsg recvmmsg recvmmsg_time64 process_vm_readv process_vm_writev getdents getdents64
        getxattr fgetxattr lgetxattr listxattr flistxattr llistxattr splice vmsplice tee copy_file_range""",
    "descriptor": """open openat openat2 creat socket accept accept4 dup dup2 dup3 pidfd_open
        pidfd_getfd eventfd eventfd2 inotify_init inotify_init1 epoll_create epoll_create1
        timerfd_create memfd_create memfd_secret signalfd signalfd4 open_tree fsopen fsmount
        fspick userfaultfd fanotify_init perf_event_open open_by_handle_at""",
}


def generate(tables, decls):
    lines = [
        "module", "", "public import Silmaril.X86.ABI.Linux.Types", "",
        "/-! Generated by scripts/x86/linux-syscalls.py from Linux v6.18.",
        "For source, profile and reproduction see docs/projects/systems/x86-abi-linux.md. -/",
        "", "@[expose] public section", "", "namespace Silmaril.X86.ABI.Linux", "",
        "namespace Prototypes", "",
        'def reserved : Prototype := ⟨"", "", []⟩',
        'def sys_ni_syscall : Prototype := ⟨"sys_ni_syscall", "kernel/sys_ni.c", []⟩',
        'def sys_uselib : Prototype := ⟨"sys_uselib", "kernel/sys_ni.c", []⟩',
    ]
    entries = list(rows(tables))
    stubs = {"sys_ni_syscall", "sys_uselib"}
    for symbol in sorted({r[3] for r in entries} - stubs - {""}):
        candidates = decls[symbol]
        if not candidates or len({tuple(a) for _, _, a in candidates}) != 1:
            raise ValueError((symbol, candidates))
        loc, count, args = candidates[0]
        if len(args) != 2 * count or len(set(args[1::2])) != count:
            raise ValueError((symbol, args))
        fields = [f'⟨"{n}", "{t}", .{wire(t)}⟩' for t, n in zip(args[::2], args[1::2])]
        lines += ["", f'def {symbol} : Prototype := ⟨"{symbol}", "{loc}",',
                  "  [" + ", ".join(fields) + "]⟩"]
    lines += ["", "end Prototypes"]
    for mode in ("Native", "I386", "X32"):
        lines += ["", f"namespace {mode}", ""]
        names = {}
        for m, nr, name, symbol, flow in entries:
            if m != mode:
                continue
            if nr in names or name in names.values():
                raise ValueError((mode, nr, name))
            names[nr] = name
            avail = "reserved" if not symbol else "stub" if symbol in stubs else "vector"
            result = next((k for k, v in RESULTS.items() if name in v.split()), "kernelLong")
            lines.append(f'def «{name}» : Signature := ⟨.{mode.lower()}, {nr}, "{name}", '
                         f'.{avail}, Prototypes.{symbol or "reserved"}, .{flow}, .{result}⟩')
        # Short blocks also keep kernel reduction of concrete selectors local.
        lines += ["", "def block : Nat → List (Option Signature)"]
        for start in range(0, max(names) + 1, 16):
            block = [f"some «{names[i]}»" if i in names else "none"
                     for i in range(start, min(start + 16, max(names) + 1))]
            if set(block) != {"none"}:
                lines += [f"  | {start // 16} => [" + ", ".join(block) + "]"]
        lines += ["  | _ => []", "", f"def limit : Nat := {max(names) + 1}", "", f"end {mode}"]
        print(f"{mode}: {len(names)} allocated")
    lines += ["", "end Silmaril.X86.ABI.Linux", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    generated = generate(*read_archive(opts.archive))
    if opts.check:
        if OUTPUT.read_bytes() != generated.encode():
            raise SystemExit(f"stale catalogue: {OUTPUT}")
    else:
        OUTPUT.write_text(generated)
