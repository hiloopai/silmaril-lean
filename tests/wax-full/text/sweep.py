#!/usr/bin/env python3
"""Scoped WAT-rendering sweep: the production driver against the reference over the corpus.

Usage: sweep.py WAX CANDIDATE [--json OUT]

For every `expect = "accept"` case of `tests/wax-full/cases/*/family.toml`, with the case's
own `args` (`-D`/`-X`), compare three renderings:
- `wax`: `CANDIDATE INPUT ARGS -f wat` against `WAX ARGS INPUT -f wat --unfold`;
- `plain`: the same with `--desugar` on both sides;
- `portable`: the candidate's opt-in portable profile (`-f wat --desugar --portable`)
  against the reference's `--desugar`.

Each output is normalized **before** comparing: comment lines (`;;`) and blank lines are
dropped. So `same` means identical after that normalization, not raw byte equality of
the two files. Block comments `(; … ;)` inside a line are kept, and they differ, because
the candidate's IR carries no source trivia.

Statuses:
- `same`;
- `whitespace-collapsed`: equal only once every run of whitespace is collapsed
  (`str.split`). This is weaker than token equality: it also collapses whitespace inside
  string literals, where it is significant;
- `same-up-to-F1` (`portable` only): differs only by F1, the type section hoisted with the
  implicit types added (`portable.same_up_to_f1`);
- `whitespace-collapsed-up-to-F1` (`portable` only): the same, but only once whitespace is
  collapsed in each field, as for `whitespace-collapsed`;
- `DIFF`;
- `unsupported`: the candidate reports the construct;
- `ref-refuses`;
- `cand-fails: …`.

The script prints the counts and the non-`same` renderings. The pinned reference is `wax`
v0.3.0, release asset `wax-linux-x86_64`, SHA-256
b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed (as in
`tests/wax-full/harness.py`). `docs/projects/wasm-wax-full-text.md` records the results
at fixed commits.
"""
import collections
import json
import pathlib
import subprocess
import sys
import tempfile
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import portable  # noqa: E402  (tests/wax-full/text/portable.py)

REPO = pathlib.Path(__file__).resolve().parents[3]


def normalize(text):
    return "".join(l + "\n" for l in text.splitlines()
                   if l.strip() and not l.strip().startswith(";;"))


def main():
    wax, cand = sys.argv[1], sys.argv[2]
    out_json = sys.argv[sys.argv.index("--json") + 1] if "--json" in sys.argv else None
    results = []
    with tempfile.TemporaryDirectory() as d:
        out = pathlib.Path(d) / "c.wat"
        for fam in sorted((REPO / "tests/wax-full/cases").iterdir()):
            if not (fam / "family.toml").exists():
                continue
            for case in tomllib.load(open(fam / "family.toml", "rb")).get("case", []):
                if case["expect"] != "accept":
                    continue
                src, args = fam / case["file"], case.get("args", [])
                for mode, extra, cextra in (("wax", [], []), ("plain", ["--desugar"], ["--desugar"]),
                                            ("portable", ["--desugar"], ["--desugar", "--portable"])):
                    ref = subprocess.run([wax, *args, str(src), "-f", "wat", "--unfold", *extra,
                                          "--color=never"], capture_output=True, text=True)
                    c = subprocess.run([cand, str(src), *args, "-f", "wat", *cextra, "-o", str(out)],
                                       capture_output=True, text=True)
                    msg = c.stdout + c.stderr
                    if ref.returncode != 0:
                        st = "ref-refuses"
                    elif c.returncode != 0:
                        first = msg.strip().splitlines()
                        st = "unsupported" if "unsupported" in msg else \
                            "cand-fails: " + (first[0] if first else f"exit {c.returncode}")
                    else:
                        a, b = normalize(ref.stdout), normalize(out.read_text())
                        f1 = mode == "portable"
                        st = "same" if a == b else \
                            "same-up-to-F1" if f1 and portable.same_up_to_f1(b, a) else \
                            "whitespace-collapsed" if a.split() == b.split() else \
                            "whitespace-collapsed-up-to-F1" if f1 and \
                            portable.same_up_to_f1(b, a, collapse=True) else "DIFF"
                    results.append((f"{fam.name}/{case['file']}", mode, st))
    counts = collections.Counter(s.split(":")[0] for _, _, s in results)
    print(f"cases {len({c for c, _, _ in results})} renderings {len(results)} {dict(counts)}")
    for r in results:
        if r[2] != "same":
            print(*r)
    if out_json:
        json.dump(results, open(out_json, "w"), indent=0)


if __name__ == "__main__":
    main()
