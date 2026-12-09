#!/usr/bin/env python3
"""Check the whole-module renderings and bytes of `Wat.ModuleTests` against the reference.

Usage: modules.py WAX WASM_TOOLS MODULE_TESTS.lean [PIPELINE_TESTS.lean]

`Silmaril/Wasm/Wax/Full/Compile/Wat/ModuleTests.lean` holds, for each fixture below, the
module that the Lean renderer prints (`<fx>Wax`, `<fx>Plain`) and the bytes the Lean
resolver and writer produce (`<fx>Hex`); its `#guard`s tie them to the Lean code. This
script ties them to the reference compiler `WAX` (release v0.3.0) and to an independent
reader, `WASM_TOOLS` (1.262.0):

1. `<fx>Wax` equals `WAX -i wat -f wat --unfold FIXTURE`, comment and blank lines dropped.
2. `<fx>Plain` equals the same with `--desugar` (no Wax-only syntax).
3. `<fx>Hex` is the binary `WAX --validate FIXTURE` writes; it passes
   `WASM_TOOLS validate --features LIST` with the fixture's explicit feature list.
4. Read-back by an independent reader: `WASM_TOOLS parse` of `<fx>Plain` validates with
   the same features, and its module, printed by `WASM_TOOLS print` without custom
   sections and with compact import groups expanded to single imports, equals the
   reference binary's. Each custom section is reported `same`, `differs`, or `absent`
   (a section the reader does not produce: Wax's `target_features` comes from
   `(@feature …)`, which plain WAT drops, and `wasm-tools` does not read the
   `instr_freq`, `call_targets` and `compilation_priority` annotations).
5. Read-back by the reference reader: `WAX -i wat -f wasm` of `<fx>Wax` gives `<fx>Hex`.

Then the `(@string …)` / `(@if …)` boundary (`tests/wax-full/text/boundary.wat`, the
`boundary…`, `specialized…` and `desugared…` definitions):

6. `boundaryWax` equals `WAX --unfold`, and `specializedWax` equals it with
   `-D debug -D release=false`. `desugaredPlain` and `desugaredHex` equal `--desugar`
   and the binary with the same definitions.
7. Without `-D`, `WAX` refuses both `--desugar` and binary output (the `(@if …)`), as the
   Lean plain mode and resolver do.
8. `WASM_TOOLS parse` of `boundaryWax` fails: it drops both annotations, and `$main` then
   calls an undefined `$log`. `WASM_TOOLS parse` of `desugaredPlain` gives the payload of
   `desugaredHex`.

Any mismatch in 1–8 is an error, and so is a custom section that `differs`, except for
the reader defects listed in `KNOWN_READER_DIFFERENCES`. Items 9–14 are described at their
functions; item 14 (`type_section`) needs only `WASM_TOOLS`.
"""
import os
import re
import subprocess
import sys
import tempfile

# (name, fixture, reference compiler flags, explicit features, number of explicit types)
FIXTURES = [
    ("text", "tests/wax-full/text/text.wat", ["-X", "custom-descriptors"],
     "mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,"
     "bulk-memory,simd,gc,exceptions,memory64,multi-memory,function-references", 3),
    ("families", "tests/wax-full/encode/families.wat", ["-X", "custom-descriptors"],
     "mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,"
     "bulk-memory,simd,relaxed-simd,gc,exceptions,legacy-exceptions,memory64,multi-memory,"
     "function-references,tail-call,threads,stack-switching,wide-arithmetic,custom-descriptors", 6),
    ("module", "tests/wax-full/encode/module.wat",
     ["-X", "custom-descriptors", "-X", "compact-import-section"],
     "mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,"
     "bulk-memory,simd,gc,exceptions,memory64,multi-memory,function-references,threads,"
     "custom-descriptors,custom-page-sizes,compact-imports", 3),
]


# Custom sections the independent reader writes differently from the reference, with the
# reason. Each is a defect of the reader, not of the rendering: the payload agrees.
KNOWN_READER_DIFFERENCES = {
    ("module", "metadata.code.branch_hint"):
        "wasm-tools 1.262.0 keys the hint to function 1, not 2; it apparently does not count the "
        "function import inside the compact import group",
}


def raw_def(lean, name):
    m = re.search(r'def ' + name + r' : String := r#"(.*?)"#', lean, re.S)
    assert m, name
    return m.group(1)


def first_line(text):
    lines = [l for l in text.splitlines() if l.strip()]
    return lines[0].strip() if lines else ""


def strip_trivia(text):
    return "".join(l + "\n" for l in text.splitlines()
                   if l.strip() and not l.strip().startswith(";;"))


def run(*args, text=True):
    return subprocess.run(list(args), check=True, capture_output=True, text=text).stdout


# A small s-expression reader for `wasm-tools print` output, to expand import groups.
def tokens(s):
    i = 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif s.startswith("(;", i):
            i = s.index(";)", i) + 2
        elif c in "()":
            yield c
            i += 1
        elif c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            yield s[i:j + 1]
            i = j + 1
        else:
            j = i
            while j < len(s) and not s[j].isspace() and s[j] not in "()":
                j += 1
            yield s[i:j]
            i = j


def parse(s):
    stack = [[]]
    for t in tokens(s):
        if t == "(":
            stack.append([])
        elif t == ")":
            x = stack.pop()
            stack[-1].append(x)
        else:
            stack[-1].append(t)
    return stack[0]


def show(x):
    return "(" + " ".join(show(y) for y in x) + ")" if isinstance(x, list) else x


def expand_imports(mod):
    out = []
    for f in mod:
        if isinstance(f, list) and f[:1] == ["import"] and len(f) > 2 and isinstance(f[2], list):
            items = [x for x in f[2:] if isinstance(x, list) and x[0] == "item"]
            shared = [x for x in f[2:] if isinstance(x, list) and x[0] != "item"]
            for it in items:
                desc = it[2] if len(it) > 2 else shared[0]
                out.append(["import", f[1], it[1], desc])
        else:
            out.append(f)
    return out


def renumber_implicit(mod, explicit):
    """Number the implicit types (those after the first `explicit` type definitions) in
    order of first use outside the type section. Upstream and the text format append
    them in different orders (see `docs/projects/wasm-wax-full-text.md`); this makes the
    two numberings comparable without hiding any other difference."""
    defs = [f for f in mod if isinstance(f, list) and f[:1] in (["type"], ["rec"])]
    count = sum(len(f) - 1 if f[0] == "rec" else 1 for f in defs)
    rest = [f for f in mod if f not in defs]
    order = []

    def scan(x):
        if isinstance(x, list):
            if len(x) == 2 and x[0] == "type" and x[1].isdigit() and int(x[1]) >= explicit:
                if int(x[1]) not in order:
                    order.append(int(x[1]))
            for y in x:
                scan(y)
    scan(rest)
    order += [i for i in range(explicit, count) if i not in order]
    new = {old: explicit + k for k, old in enumerate(order)}

    def sub(x):
        if isinstance(x, list):
            if len(x) == 2 and x[0] == "type" and x[1].isdigit() and int(x[1]) in new:
                return ["type", str(new[int(x[1])])]
            return [sub(y) for y in x]
        return x
    flat = []
    for f in defs:
        flat += f[1:] if f[0] == "rec" else [f]
    implicit = flat[explicit:]
    by_new = sorted(range(len(implicit)), key=lambda k: new[explicit + k])
    reordered = [implicit[k] for k in by_new]
    return [f for f in defs if f not in implicit] + reordered + [sub(f) for f in rest]


def payload_print(wasm_tools, wasm, d, explicit, renumber):
    stripped = d + "/stripped.wasm"
    run(wasm_tools, "strip", "-a", wasm, "-o", stripped)
    mod = parse(run(wasm_tools, "print", stripped))[0]
    mod = expand_imports(mod)
    if renumber:
        mod = renumber_implicit(mod, explicit)
    return "\n".join(show(f) for f in mod)


def custom_sections(wasm_tools, wasm):
    out = {}
    for line in run(wasm_tools, "objdump", wasm).splitlines():
        m = re.match(r'\s*custom "([^"]+)"\s*\|\s*(0x[0-9a-f]+)\s*-\s*(0x[0-9a-f]+)', line)
        if m:
            out[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16))
    data = open(wasm, "rb").read()
    return {k: data[a:b] for k, (a, b) in out.items()}


BOUNDARY = "tests/wax-full/text/boundary.wat"
DEFINES = ["-D", "debug", "-D", "release=false"]
GC = ("mvp,mutable-global,saturating-float-to-int,sign-extension,reference-types,multi-value,"
      "bulk-memory,simd,gc,exceptions,function-references")


def boundary(wax, wasm_tools, lean):
    get = lambda n: raw_def(lean, n)
    unfold = lambda *a: strip_trivia(run(wax, *a, "-i", "wat", "-f", "wat", "--unfold", BOUNDARY))
    checks = [
        ("boundary wax rendering", unfold() == get("boundaryWax")),
        ("specialized wax rendering", unfold(*DEFINES) == get("specializedWax")),
        ("desugared plain rendering", unfold(*DEFINES, "--desugar") == get("desugaredPlain")),
    ]
    refused = lambda *a: subprocess.run([wax, *a], capture_output=True, text=True)
    r1 = refused("-i", "wat", "-f", "wat", "--unfold", "--desugar", BOUNDARY)
    with tempfile.TemporaryDirectory() as d:
        r2 = refused("--validate", BOUNDARY, "-o", d + "/refused.wasm")
    checks.append(("wax refuses --desugar without -D",
                   r1.returncode != 0 and "cannot be desugared" in r1.stdout + r1.stderr))
    checks.append(("wax refuses binary output without -D",
                   r2.returncode != 0 and "cannot be emitted" in r2.stdout + r2.stderr))
    with tempfile.TemporaryDirectory() as d:
        ref = d + "/ref.wasm"
        run(wax, *DEFINES, "--validate", BOUNDARY, "-o", ref)
        run(wasm_tools, "validate", "--features", GC, ref)
        checks.append(("desugared bytes", open(ref, "rb").read().hex() == get("desugaredHex")))
        ext = d + "/ext.wat"
        open(ext, "w").write(get("boundaryWax"))
        r3 = subprocess.run([wasm_tools, "parse", ext, "-o", d + "/ext.wasm"],
                            capture_output=True, text=True)
        print("boundary wasm-tools on the wax rendering: " +
              (r3.stderr.strip().splitlines()[0] if r3.returncode else "parsed"))
        checks.append(("wasm-tools drops the extensions and rejects the result",
                       r3.returncode != 0 and "$log" in r3.stderr))
        plain = d + "/plain.wat"
        open(plain, "w").write(get("desugaredPlain"))
        rb = d + "/rb.wasm"
        run(wasm_tools, "parse", plain, "-o", rb)
        run(wasm_tools, "validate", "--features", GC, rb)
        checks.append(("desugared wasm-tools read-back payload",
                       payload_print(wasm_tools, rb, d, 1, False) ==
                       payload_print(wasm_tools, ref, d, 1, False)))
    ok = True
    for name, good in checks:
        print(f"{name} {'ok' if good else 'MISMATCH'}")
        ok &= good
    return ok


PIPELINE = "tests/wax-full/text/pipeline.wax"


def pipeline(wax, wasm_tools, tests_file):
    """9. `Wat.PipelineTests`: Wax source through parse, lowering, rendering and resolution
    equals the reference compiler's WAT (`--unfold`, and `--desugar`) and binary."""
    if tests_file is None:
        print("pipeline skipped (no PipelineTests.lean given)")
        return True
    lean = open(tests_file).read()
    get = lambda n: raw_def(lean, n)
    flags = ["-X", "custom-descriptors"]
    wat = lambda *a: run(wax, *flags, PIPELINE, "-f", "wat", "--unfold", *a)
    checks = [("pipeline source is the fixture", get("pipelineSource") == open(PIPELINE).read()),
              ("pipeline wax rendering", wat() == get("pipelineWax")),
              ("pipeline plain rendering", wat("--desugar") == get("pipelinePlain"))]
    with tempfile.TemporaryDirectory() as d:
        ref = d + "/p.wasm"
        run(wax, *flags, "--validate", PIPELINE, "-o", ref)
        run(wasm_tools, "validate", "--features", GC, ref)
        checks.append(("pipeline bytes", open(ref, "rb").read().hex() == get("pipelineHex")))
    ok = True
    for name, good in checks:
        print(f"{name} {'ok' if good else 'MISMATCH'}")
        ok &= good
    return ok


COND = [("itemsElseWax", "tests/wax-full/cases/conditional/items-else.wax"),
        ("exportGuardWax", "tests/wax-full/cases/conditional/export-guard.wax"),
        ("stmtIfWax", "tests/wax-full/text/stmt-if.wax")]


def conditionals(wax, lean):
    """10. Unresolved conditionals (`Wat.ModuleTests`): module-level and instruction-level
    `(@if …)` render as `WAX -f wat --unfold` prints them (comment lines dropped), and
    `--desugar` refuses them, as plain mode does."""
    ok = True
    for name, path in COND:
        want = raw_def(lean, name)
        got = strip_trivia(run(wax, "-i", "wax", "-f", "wat", "--unfold", path))
        good = got == want
        print(f"conditional {name} {'ok' if good else 'MISMATCH'}")
        ok &= good
    r = subprocess.run([wax, "-f", "wat", "--unfold", "--desugar", COND[2][1]],
                       capture_output=True, text=True)
    good = r.returncode != 0 and "cannot be desugared" in r.stdout + r.stderr
    print(f"conditional desugar refused {'ok' if good else 'MISMATCH'}")
    return ok and good


COND_DIR = "tests/wax-full/text/cond/"
COND_TESTS = "Silmaril/Wasm/Wax/Full/Compile/Wat/CondTests.lean"
# (definition prefix, fixture, -D definitions, every guard resolved?)
GUARDS = [("callNone", "guarded-call.wax", [], False),
          ("callTrace", "guarded-call.wax", ["-D", "trace"], True),
          ("nestNone", "nested-guard.wax", [], False),
          ("nestA", "nested-guard.wax", ["-D", "a"], False),
          ("nestB", "nested-guard.wax", ["-D", "b"], False),
          ("nestNotA", "nested-guard.wax", ["-D", "a=false"], True),
          ("nestANotB", "nested-guard.wax", ["-D", "a", "-D", "b=false"], True),
          ("thenOnly", "then-only.wax", [], False)]


# The diagnostic each mode must give for a guard left open, from the reference compiler
# (`Conditional_in_binary`, desugar's refusal). A candidate's refusal counts only with the
# same diagnostic; any other failure is not a refusal.
REFUSAL = {"plain": "cannot be desugared to plain WebAssembly text",
           "binary": "cannot be emitted to the WebAssembly binary format"}


def read_text(path):
    with open(path) as f:
        return f.read()


def read_bytes(path):
    with open(path, "rb") as f:
        return f.read()


def refusal_ok(r, mode):
    """A process result is the expected refusal: a normal nonzero exit (not a signal) whose
    output carries the mode's diagnostic."""
    return r.returncode > 0 and REFUSAL[mode] in r.stdout + r.stderr


def candidate_guard(candidate, path, defs, resolved, d, ref_wat, ref_plain, ref_wasm):
    """The candidate compiler's production lowering on one configuration, in three modes.
    Verdicts:
    - `same`: exit 0 and the promised output equals the reference's;
    - `refused`: the expected refusal, a nonzero exit with the mode's diagnostic, where
      the reference refuses too;
    - `unsupported`: a nonzero exit reporting the construct as not lowered;
    - `CRASHED (signal N)`;
    - `MISSING OUTPUT`: exit 0 without the promised file;
    - `DIFFERS (…)`: anything else, including a refusal with another diagnostic, or an
      acceptance where the reference refuses.

    `ref_wat` and `ref_plain` are the reference's Wax and plain WAT (comment and blank lines
    dropped), and `ref_wasm` the path of its binary; `ref_plain` and `ref_wasm` are only
    read when every guard is resolved."""
    def outcome(mode, r, out_file, compare):
        msg = r.stdout + r.stderr
        if r.returncode < 0:
            return f"CRASHED (signal {-r.returncode})"
        if r.returncode != 0:
            if compare is None and refusal_ok(r, mode):
                return "refused"
            if "unsupported" in msg:
                return "unsupported"
            return f"DIFFERS (exit {r.returncode}: {first_line(msg)})"
        if compare is None:
            return "DIFFERS (accepted where the reference refuses)"
        if not os.path.isfile(out_file) or os.path.getsize(out_file) == 0:
            return "MISSING OUTPUT"
        return "same" if compare(out_file) else "DIFFERS (output)"

    cw = subprocess.run([candidate, path, *defs, "-f", "wat", "-o", d + "/c.wat"],
                        capture_output=True, text=True)
    yield "wat", outcome("wat", cw, d + "/c.wat",
                         lambda f: strip_trivia(read_text(f)) == ref_wat)
    cp = subprocess.run([candidate, path, *defs, "-f", "wat", "--desugar", "-o", d + "/c.plain.wat"],
                        capture_output=True, text=True)
    yield "plain", outcome("plain", cp, d + "/c.plain.wat",
                           (lambda f: strip_trivia(read_text(f)) == ref_plain)
                           if resolved else None)
    cb = subprocess.run([candidate, path, *defs, "-o", d + "/c.wasm"], capture_output=True, text=True)
    yield "binary", outcome("binary", cb, d + "/c.wasm",
                            (lambda f: read_bytes(f) == read_bytes(ref_wasm))
                            if resolved else None)


def strict_mode():
    """WAX_CANDIDATE_STRICT: unset, `1` (Wax WAT verdicts) or `all` (all three modes). Any
    other value, including the empty string, is an error, and so is a strict flag without
    WAX_CANDIDATE: a strict run must not pass by skipping the candidate."""
    strict = os.environ.get("WAX_CANDIDATE_STRICT")
    if strict is None:
        return None
    if strict not in ("1", "all"):
        raise SystemExit(f"WAX_CANDIDATE_STRICT must be 1 or all, not {strict!r}")
    if not os.environ.get("WAX_CANDIDATE"):
        raise SystemExit("WAX_CANDIDATE_STRICT is set but no candidate is configured (WAX_CANDIDATE)")
    return strict


def statement_guards(wax, candidate):
    """11. Statement-level guards (`Wat.CondTests`, constructed target IR): every
    expectation is the reference's output for its `-D` configuration. Where a guard stays
    unresolved, the reference refuses `--desugar` and binary output with the
    mode's diagnostic (`REFUSAL`).

    With WAX_CANDIDATE=EXE, the candidate compiler's production lowering (on main: #8075)
    is compared with the reference on the same configurations, in three modes:
    - `wat`: the candidate's Wax WAT (`-f wat`) against `--unfold`;
    - `plain`: `-f wat --desugar`, which must equal the reference's plain WAT where every
      guard is resolved, and must be refused with the desugar diagnostic where a guard
      stays open;
    - `binary`: the binary, which must equal the reference's bytes where every guard is
      resolved, and must be refused with the binary diagnostic where a guard stays open.

    The comparison is reported. WAX_CANDIDATE_STRICT=1 makes only the `wat` verdicts fail
    the run; WAX_CANDIDATE_STRICT=all makes all three fail it. Only `same` and `refused`
    pass a strict run: a crash, missing output, another diagnostic, or `unsupported` fails
    it."""
    strict = strict_mode()
    lean = open(COND_TESTS).read()
    ok = True
    for name, fx, defs, resolved in GUARDS:
        path = COND_DIR + fx
        got = strip_trivia(run(wax, *defs, path, "-f", "wat", "--unfold"))
        checks = [("wax", got == raw_def(lean, name + "Wax"))]
        with tempfile.TemporaryDirectory() as d:
            des = subprocess.run([wax, *defs, path, "-f", "wat", "--unfold", "--desugar"],
                                 capture_output=True, text=True)
            binr = subprocess.run([wax, *defs, path, "-o", d + "/o.wasm"],
                                  capture_output=True, text=True)
            if resolved:
                checks.append(("plain", des.returncode == 0 and
                               strip_trivia(des.stdout) == raw_def(lean, name + "Plain")))
                checks.append(("bytes", binr.returncode == 0 and
                               open(d + "/o.wasm", "rb").read().hex() == raw_def(lean, name + "Hex")))
            else:
                checks.append(("plain refused", refusal_ok(des, "plain")))
                checks.append(("binary refused", refusal_ok(binr, "binary")))
            if candidate:
                for what, verdict in candidate_guard(candidate, path, defs, resolved, d, got,
                                                     strip_trivia(des.stdout), d + "/o.wasm"):
                    print(f"guards {name} candidate {what}: {verdict}")
                    if strict == "all" or (strict == "1" and what == "wat"):
                        ok &= verdict in ("same", "refused")
        for what, good in checks:
            print(f"guards {name} {what} {'ok' if good else 'MISMATCH'}")
            ok &= good
    return ok


LAYOUT = "tests/wax-full/text/layout.wax"
LAYOUT_TESTS = "Silmaril/Wasm/Wax/Full/Compile/Wat/LayoutTests.lean"


def layout(wax):
    """12. `Wat.LayoutTests`: the embedded source is the layout fixture, and the embedded
    Wax WAT, plain WAT and bytes are the reference's outputs for it (no comment lines are
    involved: the fixture has none)."""
    lean = open(LAYOUT_TESTS).read()
    checks = [("layout source is the fixture", raw_def(lean, "layoutSource") == read_text(LAYOUT)),
              ("layout wax", run(wax, LAYOUT, "-f", "wat", "--unfold") == raw_def(lean, "layoutWax")),
              ("layout plain",
               run(wax, LAYOUT, "-f", "wat", "--unfold", "--desugar") == raw_def(lean, "layoutPlain"))]
    with tempfile.TemporaryDirectory() as d:
        run(wax, "--validate", LAYOUT, "-o", d + "/l.wasm")
        checks.append(("layout bytes", read_bytes(d + "/l.wasm").hex() == raw_def(lean, "layoutHex")))
    ok = True
    for name, good in checks:
        print(f"{name} {'ok' if good else 'MISMATCH'}")
        ok &= good
    return ok


SUGAR_TESTS = "Silmaril/Wasm/Wax/Full/Compile/Wat/SugarTests.lean"
SUGAR = [("defaultType", "strings/default_type.wax"), ("expectedType", "strings/expected_type.wax"),
         ("wideFromBytes", "strings/wide_from_bytes.wax"),
         ("globalString", "strings/global_string.wax"), ("chars", "strings/chars.wax")]


def notations(wax):
    """13. `Wat.SugarTests` (constructed IR): the Wax WAT expectations are `--unfold`, the
    plain ones `--unfold --desugar`, the bytes the reference binary (comment and blank lines
    dropped from both WAT forms)."""
    lean = open(SUGAR_TESTS).read()
    ok = True
    for name, case in SUGAR:
        path = "tests/wax-full/cases/" + case
        with tempfile.TemporaryDirectory() as d:
            run(wax, path, "-o", d + "/s.wasm")
            checks = [
                ("wax", strip_trivia(run(wax, path, "-f", "wat", "--unfold")) == raw_def(lean, name + "Wax")),
                ("plain", strip_trivia(run(wax, path, "-f", "wat", "--unfold", "--desugar"))
                 == raw_def(lean, name + "Plain")),
                ("bytes", read_bytes(d + "/s.wasm").hex() == raw_def(lean, name + "Hex"))]
        for what, good in checks:
            print(f"notation {name} {what} {'ok' if good else 'MISMATCH'}")
            ok &= good
    return ok


TYPE_SECTION_TESTS = "Silmaril/Wasm/Wax/Full/Compile/Wat/TypeSectionTests.lean"
# (fixture, whether its portable WAT pins an inline use with `(type x)`, whether the
# pinned reader needs the pin). `recShadow` has no pin: wasm-tools 1.262, like the hoisting,
# does not match an inline use against a member of a larger recursion group, so reading it
# back still checks that the unpinned use lands on the interned type.
TYPE_SECTION = [("mixedRefs", True, True), ("dupExplicit", False, False),
                ("recShadow", False, False), ("blockAndIndirect", True, True)]


def non_custom_sections(data):
    """The non-custom sections of a module, (id, bytes) in order; ValueError if malformed."""
    if data[:8] != b"\0asm\1\0\0\0":
        raise ValueError("not a Wasm module")
    i, out = 8, []
    while i < len(data):
        sid, i = data[i], i + 1
        n = shift = 0
        while True:
            if i >= len(data):
                raise ValueError("truncated section size")
            b, i = data[i], i + 1
            n |= (b & 0x7F) << shift
            shift += 7
            if b < 0x80:
                break
        if i + n > len(data):
            raise ValueError("section past the end")
        if sid != 0:
            out.append((sid, data[i:i + n]))
        i += n
    return out


def reassembles(wasm_tools, wat_text, hex_bytes, d):
    """`WASM_TOOLS parse` of `wat_text` has the non-custom sections of `hex_bytes`."""
    with open(d + "/s.wat", "w") as f:
        f.write(wat_text)
    p = subprocess.run([wasm_tools, "parse", d + "/s.wat", "-o", d + "/s.wasm"],
                       capture_output=True, text=True)
    return p.returncode == 0 and \
        non_custom_sections(read_bytes(d + "/s.wasm")) == non_custom_sections(bytes.fromhex(hex_bytes))


def type_section(wasm_tools):
    """14. `Wat.TypeSectionTests` (constructed IR, adversarial spellings): the pinned reader
    reads each fixture's portable WAT (`<fx>Portable`, F1) back to the non-custom
    sections of its bytes (`<fx>Hex`); both are `#guard`ed against the Lean code. Control:
    with its `(type x)` pins removed, a fixture whose pin is needed no longer reassembles
    (the reader resolves the inline use to another index), and one whose pin is
    conservative still does."""
    lean = open(TYPE_SECTION_TESTS).read()
    ok = True
    for name, pinned, needed in TYPE_SECTION:
        text, hx = raw_def(lean, name + "Portable"), raw_def(lean, name + "Hex")
        with tempfile.TemporaryDirectory() as d:
            checks = [("reassembles", reassembles(wasm_tools, text, hx, d))]
            unpinned = re.sub(r" \(type \d+\)(?= \(param)", "", text)
            checks.append(("pin present" if pinned else "no pin", (unpinned != text) == pinned))
            if pinned:
                checks.append(("without pins differs" if needed else "pin conservative",
                               reassembles(wasm_tools, unpinned, hx, d) != needed))
        for what, good in checks:
            print(f"type-section {name} {what} {'ok' if good else 'MISMATCH'}")
            ok &= good
    return ok


def main():
    wax, wasm_tools, lean_file = sys.argv[1:4]
    lean = open(lean_file).read()
    strict_mode()  # fail fast on a strict flag without a candidate
    ok = True
    for fx, path, flags, features, explicit in FIXTURES:
        assert "all" not in features.split(",")
        exp_wax, exp_plain, exp_hex = (raw_def(lean, fx + k) for k in ("Wax", "Plain", "Hex"))
        unfold = strip_trivia(run(wax, *flags, "-i", "wat", "-f", "wat", "--unfold", path))
        desugared = strip_trivia(run(wax, *flags, "-i", "wat", "-f", "wat", "--unfold",
                                     "--desugar", path))
        checks = [("wax rendering", unfold == exp_wax), ("plain rendering", desugared == exp_plain)]
        with tempfile.TemporaryDirectory() as d:
            ref = d + "/ref.wasm"
            run(wax, *flags, "--validate", path, "-o", ref)
            run(wasm_tools, "validate", "--features", features, ref)
            checks.append(("bytes", open(ref, "rb").read().hex() == exp_hex))
            plain = d + "/plain.wat"
            open(plain, "w").write(exp_plain)
            reread = d + "/reread.wasm"
            run(wasm_tools, "parse", plain, "-o", reread)
            run(wasm_tools, "validate", "--features", features, reread)
            same = (payload_print(wasm_tools, reread, d, explicit, False) ==
                    payload_print(wasm_tools, ref, d, explicit, False))
            renumbered = (payload_print(wasm_tools, reread, d, explicit, True) ==
                          payload_print(wasm_tools, ref, d, explicit, True))
            if same:
                checks.append(("wasm-tools read-back payload", True))
            else:
                print(f"{fx} wasm-tools read-back payload differs in implicit type numbering only: "
                      f"{'yes' if renumbered else 'NO'}")
                checks.append(("wasm-tools read-back payload up to implicit type numbering",
                               renumbered))
            ours = d + "/wax.wat"
            open(ours, "w").write(exp_wax)
            back = d + "/back.wasm"
            run(wax, *flags, "-i", "wat", "-f", "wasm", ours, "-o", back)
            checks.append(("wax read-back bytes", open(back, "rb").read().hex() == exp_hex))
            ref_cs, back_cs = custom_sections(wasm_tools, ref), custom_sections(wasm_tools, reread)
        for name, good in checks:
            print(f"{fx} {name} {'ok' if good else 'MISMATCH'}")
            ok &= good
        for name, payload in ref_cs.items():
            state = ("absent" if name not in back_cs else
                     "same" if back_cs[name] == payload else "differs")
            known = KNOWN_READER_DIFFERENCES.get((fx, name))
            if state == "differs" and known:
                print(f"{fx} custom {name} differs (known reader defect: {known})")
            else:
                print(f"{fx} custom {name} {state}")
                ok &= state != "differs"
    ok &= boundary(wax, wasm_tools, lean)
    ok &= pipeline(wax, wasm_tools, sys.argv[4] if len(sys.argv) > 4 else None)
    ok &= conditionals(wax, lean)
    ok &= statement_guards(wax, os.environ.get("WAX_CANDIDATE"))
    ok &= layout(wax)
    ok &= notations(wax)
    ok &= type_section(wasm_tools)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
