"""The committed .wasm inputs of the decompilation corpus, written byte by byte.

Usage: python3 -I tests/wax-full/decompile/binaries.py [--check]

Writes cases/noncanonical/*.wasm, cases/metadata/*.wasm and cases/rejects/*.wasm from the
definitions below, or with --check fails when a committed file differs from its definition. Each
module is small and spelled out here so that the encoding choices are reviewable: these are
ordinary modules in valid but non-canonical encodings (what another producer may legally emit),
modules carrying custom sections, and malformed or invalid ones for the reject cases. They are
written without Wax and without wasm-tools, so they are independent of both.
"""

import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent / "cases"
MAGIC = b"\x00asm\x01\x00\x00\x00"
I32, I64, F64 = 0x7F, 0x7E, 0x7C


def u(n, width=None):
    """Unsigned LEB128, padded to `width` bytes when given (overlong but valid up to the type's
    maximum length: 5 bytes for u32)."""
    out = bytearray()
    while True:
        b, n = n & 0x7F, n >> 7
        out.append(b)
        if n == 0:
            break
    while width is not None and len(out) < width:
        out.append(0)
    for i in range(len(out) - 1):
        out[i] |= 0x80
    return bytes(out)


def s(n, width=None):
    """Signed LEB128, padded with sign-extension bytes to `width` (max 5 for s32, 10 for s64)."""
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        done = (n == 0 and not b & 0x40) or (n == -1 and b & 0x40)
        out.append(b)
        if done:
            break
    pad = 0x7F if n == -1 else 0x00
    while width is not None and len(out) < width:
        out.append(pad)
    for i in range(len(out) - 1):
        out[i] |= 0x80
    return bytes(out)


def vec(items, width=None):
    return u(len(items), width) + b"".join(items)


def name(t, width=None):
    b = t.encode("utf-8") if isinstance(t, str) else t
    return u(len(b), width) + b


def section(sid, payload, width=None):
    return bytes([sid]) + u(len(payload), width) + payload


def custom(nm, payload, width=None):
    return section(0, name(nm) + payload, width)


def functype(params, results):
    return b"\x60" + vec([bytes([p]) for p in params]) + vec([bytes([r]) for r in results])


def body(locals_runs, code, width=None):
    """locals_runs: [(count, type)], code: the instruction bytes without the final `end`."""
    b = vec([u(n) + bytes([t]) for n, t in locals_runs]) + code + b"\x0b"
    return u(len(b), width) + b


def export_func(nm, idx, width=None):
    return name(nm) + b"\x00" + u(idx, width)


def names_section(module=None, funcs=(), locals_=()):
    out = b""
    if module is not None:
        out += b"\x00" + name(name(module))  # subsection 0: size-prefixed module name
    if funcs:
        out += b"\x01" + name(vec([u(i) + name(n) for i, n in funcs]))
    if locals_:
        out += b"\x02" + name(vec([u(f) + vec([u(i) + name(n) for i, n in ls]) for f, ls in locals_]))
    return custom("name", out)


# ---------------------------------------------------------------------------------------------
# Valid modules in non-canonical encodings. The reference module: (func (param i32) (result i32)
# local.get 0 i32.const 1 i32.add) exported as "inc".

INC_CODE = b"\x20" + u(0) + b"\x41" + s(1) + b"\x6a"


def inc_module(w=None, code=INC_CODE, runs=()):
    return (MAGIC
            + section(1, vec([functype([I32], [I32])], w), w)
            + section(3, vec([u(0, w)], w), w)
            + section(7, vec([export_func("inc", 0, w)], w), w)
            + section(10, vec([body(list(runs), code, w)], w), w))


NONCANONICAL = {
    # Every section size, vector count, index and body size padded to 5 bytes.
    "padded_sizes.wasm": inc_module(w=5),
    # The instruction immediates padded: local index (u32, 5 bytes), i32.const 1 (s32, 5 bytes).
    "padded_immediates.wasm": inc_module(code=b"\x20" + u(0, 5) + b"\x41" + s(1, 5) + b"\x6a"),
    # Negative and 64-bit constants at their maximum lengths: i32.const -1 in 5 bytes,
    # i64.const -2 in 10 bytes, i64.const 3 in 10 bytes; returns i32.wrap(i64.add) + (-1).
    "padded_signed.wasm": (MAGIC
        + section(1, vec([functype([], [I32])]))
        + section(3, vec([u(0)]))
        + section(7, vec([export_func("k", 0)]))
        + section(10, vec([body([], b"\x42" + s(-2, 10) + b"\x42" + s(3, 10) + b"\x7c\xa7"
                                + b"\x41" + s(-1, 5) + b"\x6a")]))),
    # Locals as split runs, including an empty run: (1 i32) (0 i64) (1 i32) (2 f64) instead of the
    # merged (2 i32) (2 f64); the body uses local 2 (the second i32).
    "split_local_runs.wasm": inc_module(
        code=b"\x20" + u(0) + b"\x21" + u(2) + b"\x20" + u(2) + b"\x41" + s(1) + b"\x6a",
        runs=[(1, I32), (0, I64), (1, I32), (2, F64)]),
    # A block type given as a type index of [] -> [i32] where the value-type short form fits.
    "blocktype_index.wasm": (MAGIC
        + section(1, vec([functype([I32], [I32]), functype([], [I32])]))
        + section(3, vec([u(0)]))
        + section(7, vec([export_func("inc", 0)]))
        + section(10, vec([body([], b"\x02" + s(1) + INC_CODE + b"\x0b")]))),
    # Memory arguments with offset and alignment padded to 5 bytes, alignment below natural.
    "padded_memarg.wasm": (MAGIC
        + section(1, vec([functype([I32], [I32])]))
        + section(3, vec([u(0)]))
        + section(5, vec([b"\x00" + u(1)]))
        + section(7, vec([export_func("load", 0)]))
        + section(10, vec([body([], b"\x20" + u(0) + b"\x28" + u(0, 5) + u(16, 5))]))),
    # Present but empty sections (imports, tables, globals, elements) around one function.
    "empty_sections.wasm": (MAGIC
        + section(1, vec([functype([I32], [I32])]))
        + section(2, vec([]))
        + section(3, vec([u(0)]))
        + section(4, vec([]))
        + section(6, vec([]))
        + section(7, vec([export_func("inc", 0)]))
        + section(9, vec([]))
        + section(10, vec([body([], INC_CODE)]))),
}

# ---------------------------------------------------------------------------------------------
# Custom sections: what a decompiler keeps of them.

PRODUCERS = vec([name("language") + vec([name("C11") + name("")]),
                 name("processed-by") + vec([name("clang") + name("19.1.0")])])
TARGET_FEATURES = vec([b"+" + name("mutable-globals"), b"+" + name("sign-ext")])

METADATA = {
    # An unknown custom section before the first section, between sections and at the end.
    "custom_interleaved.wasm": (MAGIC
        + custom("acme.first", b"\x01\x02\x03")
        + section(1, vec([functype([I32], [I32])]))
        + custom("acme.between", b"hello")
        + section(3, vec([u(0)]))
        + section(7, vec([export_func("inc", 0)]))
        + section(10, vec([body([], INC_CODE)]))
        + custom("acme.last", b"")),
    # The conventional tool-convention sections of an LLVM build: producers and target_features.
    "producers_target_features.wasm": inc_module() + custom("producers", PRODUCERS)
        + custom("target_features", TARGET_FEATURES),
    # A name section with a module name, a function name and local names, as LLVM writes it.
    "name_section.wasm": inc_module() + names_section("libinc", [(0, "inc_impl")], [(0, [(0, "n")])]),
    # A name section placed first, before the type section (custom sections may appear anywhere).
    "name_section_first.wasm": MAGIC + names_section(None, [(0, "early")]) + inc_module()[8:],
    # A sourceMappingURL section (the external source map convention).
    "source_mapping_url.wasm": inc_module() + custom("sourceMappingURL", name("inc.wasm.map")),
}

# ---------------------------------------------------------------------------------------------
# Rejected inputs: malformed bytes (the decoder must refuse them) and an invalid module.

REJECTS = {
    # A u32 LEB128 in 6 bytes: longer than the 5 a u32 may take.
    "leb_too_long.wasm": inc_module(code=b"\x20" + b"\x80\x80\x80\x80\x80\x00" + b"\x41" + s(1) + b"\x6a"),
    # The code section's declared size runs past the end of the module.
    "section_overrun.wasm": inc_module()[:-1],
    # A wrong version field (2 instead of 1).
    "bad_version.wasm": b"\x00asm\x02\x00\x00\x00" + inc_module()[8:],
    # Function and code sections with different counts.
    "count_mismatch.wasm": (MAGIC
        + section(1, vec([functype([I32], [I32])]))
        + section(3, vec([u(0), u(0)]))
        + section(10, vec([body([], INC_CODE)]))),
    # An export name that is not UTF-8.
    "export_name_not_utf8.wasm": (MAGIC
        + section(1, vec([functype([I32], [I32])]))
        + section(3, vec([u(0)]))
        + section(7, vec([name(b"\xff\xfe") + b"\x00" + u(0)]))
        + section(10, vec([body([], INC_CODE)]))),
    # An unknown section id (0x20).
    "unknown_section.wasm": inc_module() + section(0x20, b"\x00"),
    # Well formed but invalid: the body adds an f32 to an i32.
    "type_mismatch.wasm": inc_module(code=b"\x20" + u(0) + b"\x43\x00\x00\x80\x3f\x6a"),
    # Well formed but invalid: local.get of a local that does not exist.
    "local_out_of_range.wasm": inc_module(code=b"\x20" + u(7) + b"\x41" + s(1) + b"\x6a"),
}

ALL = {"noncanonical": NONCANONICAL, "metadata": METADATA, "rejects": REJECTS}


def main():
    check = "--check" in sys.argv[1:]
    bad = []
    for fam, mods in ALL.items():
        d = HERE / fam
        d.mkdir(parents=True, exist_ok=True)
        for fname, data in mods.items():
            p = d / fname
            if check:
                if not p.is_file() or p.read_bytes() != data:
                    bad.append(f"{fam}/{fname}")
            else:
                p.write_bytes(data)
        if check:
            stray = {p.name for p in d.glob("*.wasm")} - set(mods)
            bad += [f"{fam}/{x} (not defined in binaries.py)" for x in sorted(stray)]
    for b in bad:
        print("FAIL: differs from its definition:", b)
    if not check:
        print("written:", sum(len(m) for m in ALL.values()), "modules")
    elif not bad:
        print("binaries ok:", sum(len(m) for m in ALL.values()), "modules")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
