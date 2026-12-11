#!/usr/bin/env python3
"""Compare Lem source ASTs and count upstream grammar reductions on successful parses."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
URL = "https://github.com/rems-project/lem.git"
REV = "3802cb04b53d5f1096a464e51ecbfb2a750a7ccd"
REJECTED = {"tests/backends/renames.lem", "tests/val_spec.lem"}
# ocamlyacc numbers source rules from 1. Bin/Hex have no lexer rules.
# The disconnected semi_backtickstrings productions are never reduced.
REACHABLE = set(range(1, 377)) - {59, 60, 362, 363, 364, 365, 366}


def run(*args, cwd=ROOT, **kwargs):
    return subprocess.check_output(args, cwd=cwd, **kwargs)


def fetch(work, remote):
    src = work / "lem"
    run("git", "init", "-q", src)
    run("git", "fetch", "-q", "--depth=1", remote, REV, cwd=src)
    run("git", "-c", "core.autocrlf=false", "checkout", "-q", "--detach", REV, cwd=src)
    return src


def checkout(work, remote):
    src = fetch(work, remote)
    fixture = ROOT / "Silmaril/Logic/Lem/Surface/Fixtures/let_rec.lem"
    if fixture.read_bytes() != (src / "tests/backends/let_rec.lem").read_bytes():
        raise SystemExit("recursive fixture differs from the pinned source")
    shutil.copy(HERE / "reference.ml", src / "src")
    run("ocamlbuild", "-use-ocamlfind", "-pkg", "yojson", "reference.native", cwd=src / "src")
    return src


def compare(exe, group, accepted):
    files = [path for path, _ in group]
    # Trace the unmodified ocamlyacc parser on accepted inputs only.
    env = dict(os.environ, OCAMLRUNPARAM="p" if accepted else "")
    with tempfile.TemporaryFile() as trace:
        rows = run(exe, *files, env=env, stderr=trace).splitlines()
        trace.seek(0)
        hits = {int(m[1]) for line in trace if (m := re.search(rb"reduce by rule (\d+)", line))}
    count = 0
    for (path, lean), row in zip(group, rows, strict=True):
        ocaml = json.loads(row)
        if (ocaml is not None) != accepted or (lean is not None) != accepted:
            raise SystemExit(f"unexpected acceptance result for {path}")
        if accepted:
            if len(ocaml) != len(lean):
                raise SystemExit(f"declaration count differs for {path}")
            for i, (a, b) in enumerate(zip(ocaml, lean)):
                if a != b:
                    raise SystemExit(f"AST differs for {path} at declaration {i + 1}")
            count += len(ocaml)
    return count, hits - {377}  # synthetic parser entry


def type_errors(src, work):
    # Reproduce tests/type_errors/tester.ml's input_line, Str.split and prelude.
    data = (src / "tests/type_errors/tests").read_bytes()
    if not data.endswith(b"\n"):
        data += b"\n"
    chunks = re.split(rb"^[ \t]*={10,}[ \t]*\n", data, flags=re.M)
    files = []
    for i, chunk in enumerate(filter(None, chunks), 1):
        p = work / f"type-error-{i}.lem"
        p.write_bytes(b"open import Pervasives_extra\n\n" + chunk)
        files.append(p)
    if len(files) != 171:
        raise SystemExit("unexpected type-error suite")
    return files


def compare_lexer(work, exe):
    # Raw Unicode, byte escapes and a splice inside a multibyte encoding.
    splice = '"λ\\xC3\\\n \t\\169" x\ny'
    good = [
        "_ _9 true true' false false_ IN INside MEM MEM2 mod mode union union' \\\\true \\\\union",
        "&& &&& || ||| ==> ==>+ --> -->> >= >=. = == ** *** *+ +. /: @: $= ^% !.: ?= ~|",
        "-> <-- <- => <| |>| |> ||] |] [| || .[ .. :+ ::: ;; ; ~{ ~~{ ( * ) (* *)",
        "\\\\ \\\\x,y \\\\(* \\\\#0\nx", "0xAfz 0xG 0o78 0O 0B102 00b1 3_4",
        'x#00123 "a.lem" 1 2\ny# 34 "broken\nz#000""suffix\nw',
        '#\t4611686018427387903 "last"\nx', '#01x', '#1 "not a directive"',
        '#1 \\\\x\r\ny', '`` `x\ry`', '"" "a\r\nb" "\\000" "\\0123" "\\x414"',
        r""" "\\\"\'\n\r\t\b" #'\'' #'\"' #'\\' #' ' """,
        " ".join(f"#'\\{n:03d}'" for n in range(1000)),
        "", " (*α (*😀\n*) ß*)\t", "x y  z\tw\nu(*λ*)v",
        "''n 'a name_2' \\\\λ \\\\😀 `λ😀`", "#0 #1",
        'x(*λ*)#0 "源.lem" notes\ny #9\nz', '# 7 "incomplete\nx',
        "0x 0o8 0b2 0Xff 0O17 0B011 001 123456789012345678901234567890",
        '"é😀" "\\195\\169" "\\xF0\\159\\x98\\128"', '"α\nβ"', splice,
        "#'\\999'", " ".join(f"#'\\x{n:02x}'" for n in range(256)),
    ]
    bad = [
        "# 123", "#2", "#10\r\n", "(*", "''0", "#'`'", "#'\"'", "#'\\12'",
        '"\\x1"', '"\\X41"', '"\\u0041"', '"\\12"', '"\\999"', '"\\\r\n x"',
        "λ", "#'λ'", "x(*😀(*α*)", "`λ\t`", "x\r\ny",
        '# 4611686018427387904 "x"\nx', '"λ\\q"', '"😀', '"\\\nx"',
        '"\\256"', '"\\xC3λ"', '"\\xF0\\x9F"', '"\\xC0\\x80"',
    ]
    # Boundaries of UTF-8 lengths, the surrogate range and the scalar ceiling.
    for digits in ("e0a080", "ed9fbf", "efbfbf", "f0908080", "f48fbfbf",
                   "e08080", "eda080", "f08fbfbf", "f4908080", "f888808080"):
        payload = bytes.fromhex(digits)
        try:
            payload.decode("utf-8")
            group = good
        except UnicodeDecodeError:
            group = bad
        group.append('"' + "".join(f"\\x{n:02x}" for n in payload) + '"')
    for n in range(256):
        (good if n < 128 else bad).append(f'"\\x{n:02x}"')
    paths = []
    for i, text in enumerate(good + bad):
        path = work / f"lex-{i}.lem"
        path.write_bytes(text.encode("utf-8"))
        paths.append(path)
    lean = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", HERE / "Compare.lean", "--lex", *paths).splitlines()
    ocaml = run(exe, "--lex", *paths).splitlines()
    for i, (text, left, right) in enumerate(zip(good + bad, lean, ocaml, strict=True)):
        ours, theirs = json.loads(left), json.loads(right)
        if (ours is not None) != (i < len(good)):
            raise SystemExit(f"unexpected lexer result for {text!r}")
        # Predict OCaml's lexbuf positions. Its string subrule leaves the
        # start on the final quote and calls new_line *after* the indentation.
        for t in ours or []:
            span = t["span"]
            if text == splice:
                for p in span.values():
                    if p["line"] == 2:
                        p["column"] -= 2
            if isinstance(t["kind"], dict) and "str" in t["kind"].get("literal", {}).get("value", {}):
                # In these quoted probes the only removed bytes belong to
                # the single splice. Internal escaped quotes remain in the spelling.
                end = span["stop"]
                raw = text.encode("utf-8")
                spelling = t["kind"]["literal"]["value"]["str"]["spelling"].encode("utf-8")
                start = end["offset"] - 2 - len(spelling) - (4 if text == splice else 0)
                expected = dict(file="", offset=start, line=raw[:start].count(b"\n") + 1,
                                column=start - raw.rfind(b"\n", 0, start))
                if span["start"] != expected:
                    raise SystemExit(f"misplaced string opening in {text!r}")
                span["start"] = dict(end, offset=end["offset"] - 1, column=end["column"] - 1)
        if ours != theirs:
            raise SystemExit(f"token or position mismatch for {text!r}")
    print(f"Lexer probes: {len(good)} token streams, {len(bad)} rejections")


def check(work, remote):
    import grammar
    import certificates
    import mly
    import lexicon

    src = checkout(work, remote)
    paths = run("git", "ls-files", "*.lem", cwd=src).decode().splitlines()
    if len(paths) != 75 or not REJECTED <= set(paths):
        raise SystemExit("unexpected upstream corpus")
    snippets = type_errors(src, work)
    run("lake", "build", "--wfail", "+Silmaril.Logic.Lem.Surface.Tests",
        "+Silmaril.Logic.Lem.Surface.Parser.Precedence.Thms",
        "+Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon.Tests",
        "+Silmaril.Logic.Lem.Surface.Parser.Certificate.Tests",
        "+Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Tests", "+Silmaril.Logic.Lem.Shallow.Replay")
    lexicon.verify(run, work, src)
    mly.verify(run, work, src)
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", HERE / "Conflict.lean")
    print("Rule 286: certified derivation and ordinary rejection on the same source")
    expected = grammar.probes(run, work, src)
    inputs = [src / p for p in paths] + snippets + list(expected)
    rows = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", HERE / "Compare.lean", *inputs).splitlines()
    good, bad = json.loads(rows[0])
    samples = []
    for i, sample in enumerate(good + bad):
        p = work / f"sample-{i + 1}.lem"
        p.write_bytes(sample.encode("utf-8"))
        samples.append(p)
    results = dict(zip(samples + inputs, map(json.loads, rows[1:]), strict=True))
    exe = src / "src/reference.native"
    compare_lexer(work, exe)
    corpus = [(src / p, results[src / p]) for p in paths if p not in REJECTED]
    count, hits = compare(exe, corpus, True)
    compare(exe, [(src / p, results[src / p]) for p in sorted(REJECTED)], False)
    if count != 7213:
        raise SystemExit(f"unexpected upstream declaration count {count}")
    print(f"Upstream corpus: {len(corpus)} ASTs, {len(REJECTED)} rejections, "
          f"{count} top-level declarations, {len(hits)} source productions")
    rejected = snippets[142]  # instance uses the postfix type expression 'a list
    count, _ = compare(exe, [(p, results[p]) for p in snippets if p != rejected], True)
    compare(exe, [(rejected, results[rejected])], False)
    print(f"Upstream type-error suite: {len(snippets)-1} ASTs, 1 rejection, {count} top-level declarations")
    _, extra = compare(exe, [(p, results[p]) for p in samples[:len(good)]], True)
    compare(exe, [(p, results[p]) for p in samples[len(good):]], False)
    print(f"Local cases: {len(good)} ASTs, {len(bad)} rejections")
    hits |= extra
    if hits != REACHABLE:
        raise SystemExit(f"missing rules {sorted(REACHABLE - hits)}, unexpected {sorted(hits - REACHABLE)}")
    grammar.verify(run, work, HERE / "Compare.lean", exe, expected, results)
    certificates.verify(run, work, HERE, exe, [p for p, tree in results.items() if tree is not None], REACHABLE)
    certificates.kernel_files(run, work, src)
    print(f"Agreement on all inputs, {len(hits)}/{len(REACHABLE)} reachable source productions")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 tests/lem/check.py [path-to-local-lem-repository]")
    remote = str(Path(sys.argv[1]).resolve()) if len(sys.argv) == 2 else URL
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), remote)
