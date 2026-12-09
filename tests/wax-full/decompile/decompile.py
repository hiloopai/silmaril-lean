"""Decompilation conformance for Wax 0.3.0: Wasm -> Wax -> Wasm, and Wax -> Wasm -> Wax -> Wasm.

Usage: python3 -I tests/wax-full/decompile/decompile.py COMMAND [OPTIONS]

  lint                  every input is declared in its family.toml, fields are well formed, every
                        required family is present, the records list exactly the declared cases.
  baseline [--update] [--family F]
                        binary direction: run the pinned reference on every Wasm input (WAT inputs
                        are assembled by the pinned wasm-tools; .wasm inputs are committed bytes) and
                        compare with cases/*/baseline.json and the expectations of family.toml.
  sources [--update]    source direction: compile every accepted case of tests/wax-full/cases,
                        decompile the binary, recompile it, and compare with sources.json and the
                        declared limits of sources.toml.
  candidate --compiler EXE [--xfail FILE] [--family F]
                        run another decompiler/compiler with the reference command line
                        (`EXE IN.wasm -f wax -o OUT.wax`, `EXE IN.wax -o OUT.wasm`) on the binary
                        direction, cross-checked with the reference both ways.
  selftest              the comparisons detect altered records, levels and expectations.
  report [--check|--write]
                        the generated block of docs/projects/wasm-wax-decompile.md.

Round-trip levels, best first (docs/projects/wasm-wax-decompile.md, "Levels"):
  bytes       the non-custom sections are byte-identical
  normalized  identical after the one normalization, N: drop custom sections, then print and
              re-parse with the pinned wasm-tools (canonical LEB128 for sizes, counts, indices and
              immediates, no empty sections, a data count section only where an instruction needs
              it; it keeps local runs and block types given by index as they are)
  differs: …  not even that; names the section ids that still differ
Shares the pins and the tool checks of ../harness.py.
"""

import argparse
import copy
import hashlib
import json
import pathlib
import re
import sys
import tempfile
import tomllib

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import harness as H  # noqa: E402  (the pins, tool checks and section helpers)

CASES = HERE / "cases"
REQUIRED_FAMILIES = [
    "mvp",
    "names",
    "refs-calls",
    "gc",
    "exceptions",
    "simd",
    "memory-proposals",
    "stack-switching",
    "metadata",
    "noncanonical",
    "rejects",
]
LEVELS = ("bytes", "normalized")
CHECKS = ("roundtrip", "faithful", "names", "custom", "fixpoint", "validate")
CASE_KEYS = {"file", "expect", "input", "args", "features", "error", "covers", "note"} | set(CHECKS)


# ---------------------------------------------------------------------------------------------
# Name sections: names are informational; the record says which input names survive.

NAME_KINDS = {0: "module", 1: "func", 2: "local", 3: "label", 4: "type", 5: "table", 6: "memory",
              7: "global", 8: "elem", 9: "data", 10: "field", 11: "tag"}
INDIRECT = {2, 3, 10}


def parse_names(payload):
    """{(kind, idx[, idx2]): name} of a `name` section payload; raises on malformed input."""
    out, pos = {}, 0

    def name(p):
        n, p = H.leb(payload, p)
        return payload[p : p + n].decode("utf-8"), p + n

    while pos < len(payload):
        sub = payload[pos]
        size, body = H.leb(payload, pos + 1)
        end, p = body + size, body
        kind = NAME_KINDS.get(sub)
        if kind == "module":
            out[("module",)], p = name(p)
        elif kind is not None:
            count, p = H.leb(payload, p)
            for _ in range(count):
                i, p = H.leb(payload, p)
                if sub in INDIRECT:
                    inner, p = H.leb(payload, p)
                    for _ in range(inner):
                        j, p = H.leb(payload, p)
                        out[(kind, i, j)], p = name(p)
                else:
                    out[(kind, i)], p = name(p)
        pos = end
    return out


def names_of(data):
    for sid, start, end, body in H.sections(data):
        if sid == 0:
            n, p = H.leb(data, body)
            if data[p : p + n] == b"name":
                return parse_names(data[p + n : end])
    return {}


def custom_check(inp, out):
    """'ok' when every custom section of the input other than `name` comes back with the same
    contents (in any position), else which are dropped or changed."""
    a = [c for c in H.split_custom(inp)[1] if c[0] != "name"]
    b = H.split_custom(out)[1]
    dropped = [n for n, h in a if n not in {x for x, _ in b}]
    changed = [n for n, h in a if n in {x for x, _ in b} and [n, h] not in b]
    if not dropped and not changed:
        return "ok"
    return "; ".join(x for x in (f"dropped {dropped}" if dropped else "", f"changed {changed}" if changed else "") if x)


def names_check(inp, out):
    """'ok' when every name of the input is kept at the same index, else the first few lost."""
    a, b = names_of(inp), names_of(out)
    lost = sorted((k for k in a if b.get(k) != a[k]), key=str)
    if not lost:
        return "ok"
    shown = ", ".join(f"{'/'.join(map(str, k))}={a[k]!r}->{b.get(k)!r}" for k in lost[:4])
    return f"lost {len(lost)} of {len(a)}: {shown}"


# ---------------------------------------------------------------------------------------------
# Levels.


def normalize(wt, data, tmp):
    """N: custom sections dropped, printed and re-parsed by the pinned wasm-tools."""
    core = H.split_custom(data)[0]
    a, t, b = tmp / "n.wasm", tmp / "n.wat", tmp / "n2.wasm"
    a.write_bytes(core)
    if H.run([wt, "print", str(a), "-o", str(t)]).returncode != 0:
        return None
    if H.run([wt, "parse", str(t), "-o", str(b)]).returncode != 0:
        return None
    return b.read_bytes()


def level(wt, inp, out, tmp):
    if H.split_custom(inp)[0] == H.split_custom(out)[0]:
        return "bytes"
    ni, no = normalize(wt, inp, tmp), normalize(wt, out, tmp)
    if ni is not None and ni == no:
        return "normalized"
    if ni is None or no is None:
        return "differs: wasm-tools cannot print/parse one side"
    return H.section_diff(ni, no)


def at_least(got, want):
    """got is at least as good a level as want (any value counts against a 'differs')."""
    rank = {"bytes": 0, "normalized": 1}
    return rank.get(got, 2) <= rank.get(want, 2)


# ---------------------------------------------------------------------------------------------
# Corpus.


def lint_case(fam, c):
    where = f"{fam}/{c.get('file', '?')}"
    if set(c) - CASE_KEYS:
        raise H.LintError(f"{where}: unknown keys {sorted(set(c) - CASE_KEYS)}")
    if not re.match(r"^[a-z0-9_-]+\.(wat|wasm)$", c.get("file", "")):
        raise H.LintError(f"{where}: file must be a .wat or .wasm input")
    if c.get("input") not in ("valid", "invalid", "malformed"):
        raise H.LintError(f"{where}: input must be valid, invalid or malformed (as wasm-tools judges it)")
    if c.get("expect") not in ("accept", "reject"):
        raise H.LintError(f"{where}: expect must be accept or reject (does the reference decompile it)")
    if not c.get("covers") or not str(c.get("note", "")).strip():
        raise H.LintError(f"{where}: covers and note are required")
    for a in c.get("args", []):
        if not (a in ("-X", "-v", "--validate") or re.match(r"^[a-z-]+(=(on|off))?$", a)):
            raise H.LintError(f"{where}: args may only be -X FEATURE or -v, not {a}")
    if c["expect"] == "reject":
        if not c.get("error") or any(k in c for k in CHECKS):
            raise H.LintError(f"{where}: a rejected input has an error substring and no checks")
    else:
        if "error" in c:
            raise H.LintError(f"{where}: an accepted input has no error")
        for k in CHECKS:
            v = c.get(k, "bytes" if k in ("roundtrip", "faithful") else "ok")
            ok = (v in LEVELS) if k in ("roundtrip", "faithful") else v == "ok"
            if not ok and not re.match(r"^limit: \S", str(v)):
                raise H.LintError(f"{where}: {k} must be {'a level' if k in ('roundtrip', 'faithful') else 'ok'} or 'limit: <reason>'")


def cmd_lint(_args):
    fams = load(None)
    names = {d.name for d, _ in fams}
    if set(REQUIRED_FAMILIES) != names:
        raise H.LintError(f"families {sorted(names)} differ from REQUIRED_FAMILIES")
    n = 0
    for d, meta in fams:
        if not meta.get("title") or not meta.get("scope"):
            raise H.LintError(f"{d.name}: title and scope are required")
        files = [c.get("file") for c in meta.get("case", [])]
        on_disk = {p.name for p in d.iterdir() if p.suffix in (".wat", ".wasm")}
        if len(set(files)) != len(files) or set(files) != on_disk:
            raise H.LintError(f"{d.name}: declared {sorted(files)} vs on disk {sorted(on_disk)}")
        for c in meta["case"]:
            lint_case(d.name, c)
        rec = d / "baseline.json"
        if not rec.is_file() or set(json.loads(rec.read_text())) != set(files):
            raise H.LintError(f"{d.name}: baseline.json does not list exactly the declared cases")
        n += len(files)
    srcs = json.loads((HERE / "sources.json").read_text())
    want = {f"{d.name}/{c['file']}" for d, meta in H.load_families() for c in meta["case"] if c["expect"] == "accept"}
    if set(srcs) != want:
        raise H.LintError("sources.json does not list exactly the accepted source cases (sources --update)")
    print(f"lint ok: {len(fams)} families, {n} binary cases, {len(srcs)} source cases")
    return 0


def load(only):
    fams = []
    for d in sorted(p for p in CASES.iterdir() if p.is_dir()):
        if not only or d.name in only:
            fams.append((d, tomllib.loads((d / "family.toml").read_text())))
    return fams


def input_bytes(wt, d, c, tmp):
    p = d / c["file"]
    if p.suffix == ".wasm":
        return p.read_bytes()
    out = tmp / "input.wasm"
    r = H.run([wt, "parse", str(p), "-o", str(out)])
    if r.returncode != 0:
        raise H.LintError(f"{d.name}/{c['file']}: wasm-tools cannot assemble it: {H.first_line(r.stderr)}")
    return out.read_bytes()


# ---------------------------------------------------------------------------------------------
# Binary direction.


def decompile(exe, inp_path, out_wax, flags):
    return H.run([exe, str(inp_path), "-i", "wasm", "-f", "wax", "-o", str(out_wax), "--color=never",
                  "--error-format=short", *flags])


def compile_wax(exe, wax_path, out_wasm, flags):
    return H.run([exe, str(wax_path), "-o", str(out_wasm), "--color=never", *flags])


def observe(wax, wt, d, c, tmp):
    inp = input_bytes(wt, d, c, tmp)
    ip = tmp / "in.wasm"
    ip.write_bytes(inp)
    obs = {"input_sha256": hashlib.sha256(inp).hexdigest(),
           "input_validate": H.wt_validate(wt, ip, c.get("features"))}
    args = c.get("args", [])
    xflags = [a for i, a in enumerate(args) if a == "-X" or (i and args[i - 1] == "-X")]
    wx = tmp / "out.wax"
    r = decompile(wax, ip, wx, args)
    obs["exit"] = r.returncode
    if r.returncode != 0:
        obs["diagnostic"] = H.short_diag(r.stderr, ip)
        return obs
    text = wx.read_bytes()
    obs["wax_sha256"] = hashlib.sha256(text).hexdigest()
    rw = tmp / "re.wasm"
    r = compile_wax(wax, wx, rw, xflags)
    if r.returncode != 0:
        obs["roundtrip"] = obs["names"] = obs["custom"] = obs["fixpoint"] = obs["validate"] = "compile-error: " + H.first_line(r.stderr)
    else:
        out = rw.read_bytes()
        obs["roundtrip"] = level(wt, inp, out, tmp)
        obs["names"] = names_check(inp, out)
        obs["custom"] = custom_check(inp, out)
        obs["validate"] = H.wt_validate(wt, rw, c.get("features"))
        # Fixpoint: decompiling the recompiled module gives the same Wax text back.
        wx2 = tmp / "out2.wax"
        r = decompile(wax, rw, wx2, args)
        obs["fixpoint"] = ("ok" if wx2.read_bytes() == text else "differs") if r.returncode == 0 else "decompile-error"
    wf, rf = tmp / "faithful.wax", tmp / "faithful.wasm"
    r = decompile(wax, ip, wf, [*args, "--faithful"])
    if r.returncode != 0:
        obs["faithful"] = "decompile-error: " + H.first_line(r.stderr)
    else:
        r = compile_wax(wax, wf, rf, xflags)
        obs["faithful"] = level(wt, inp, rf.read_bytes(), tmp) if r.returncode == 0 else "compile-error: " + H.first_line(r.stderr)
    return obs


def expect_problems(c, obs):
    p = []
    want_input = c["input"]
    got_input = "valid" if obs["input_validate"] == "ok" else "not valid"
    if (want_input == "valid") != (got_input == "valid"):
        p.append(f"input declared {want_input}, wasm-tools says {obs['input_validate']}")
    if c["expect"] == "reject":
        if obs["exit"] == 0:
            return p + ["expected the reference to reject the input, it decompiled it"]
        if obs["exit"] != 128:
            p.append(f"expected exit 128, got {obs['exit']}")
        if c["error"] not in obs.get("diagnostic", ""):
            p.append(f"diagnostic {obs.get('diagnostic')!r} lacks {c['error']!r}")
        return p
    if obs["exit"] != 0:
        return p + [f"expected the reference to decompile it, exit {obs['exit']}: {obs.get('diagnostic')}"]
    for k in CHECKS:
        want = c.get(k, "bytes" if k in ("roundtrip", "faithful") else "ok")
        got = obs[k]
        if want.startswith("limit: "):
            if got in LEVELS + ("ok",):
                p.append(f"{k}: declared '{want}' but got {got}; remove the limit")
        elif got != want:
            p.append(f"{k}: expected {want}, got {got}")
    return p


def run_family_records(rec_path, update, new, failures):
    recorded = json.loads(rec_path.read_text()) if rec_path.is_file() else {}
    if update:
        rec_path.write_text(json.dumps(new, indent=1, sort_keys=True) + "\n")
        return
    for k in sorted(set(recorded) | set(new)):
        if recorded.get(k) != new.get(k):
            for f in sorted(set(recorded.get(k, {})) | set(new.get(k, {}))):
                a, b = recorded.get(k, {}).get(f), new.get(k, {}).get(f)
                if a != b:
                    failures.append(f"{rec_path.parent.name}/{k}: record {f}: committed {a!r}, observed {b!r}")


def cmd_baseline(args):
    wax, wt = H.reference_tools()
    failures, n = [], 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        for d, meta in load(args.family):
            new = {}
            for c in meta["case"]:
                lint_case(d.name, c)
                obs = observe(wax, wt, d, c, tmp)
                new[c["file"]] = obs
                probs = expect_problems(c, obs)
                failures += [f"{d.name}/{c['file']}: {x}" for x in probs]
                print(("FAIL " if probs else "ok   ") + f"{d.name}/{c['file']} ({c['expect']}, {obs.get('roundtrip', '-')})")
                n += 1
            run_family_records(d / "baseline.json", args.update, new, failures)
    for f in failures:
        print("FAIL", f)
    print(f"{n} binary cases, {len(failures)} problems")
    return 1 if failures else 0


# ---------------------------------------------------------------------------------------------
# Source direction: tests/wax-full/cases, compile, decompile, recompile.


def source_limits():
    t = tomllib.loads((HERE / "sources.toml").read_text())
    out = {}
    for e in t.get("limit", []):
        if set(e) != {"cases", "check", "reason"} or e["check"] not in SOURCE_WANT:
            raise H.LintError(f"sources.toml: bad limit entry {e}")
        for case in e["cases"]:
            out[(case, e["check"])] = e["reason"]
    return out


def observe_source(wax, wt, d, c, tmp):
    args = c.get("args", [])
    xflags = [a for i, a in enumerate(args) if a == "-X" or (i and args[i - 1] == "-X")]
    w1, x, w2 = tmp / "s1.wasm", tmp / "s.wax", tmp / "s2.wasm"
    r = compile_wax(wax, d / c["file"], w1, args)
    if r.returncode != 0:
        return {"compile": "error: " + H.first_line(r.stderr)}
    first = w1.read_bytes()
    obs = {}
    r = decompile(wax, w1, x, xflags)
    if r.returncode != 0:
        return {"roundtrip": "decompile-error: " + H.first_line(r.stderr)}
    text = x.read_bytes()
    r = compile_wax(wax, x, w2, xflags)
    if r.returncode != 0:
        obs["roundtrip"] = obs["names"] = obs["custom"] = obs["fixpoint"] = "compile-error: " + H.first_line(r.stderr)
    else:
        second = w2.read_bytes()
        obs["roundtrip"] = level(wt, first, second, tmp)
        obs["names"] = names_check(first, second)
        obs["custom"] = custom_check(first, second)
        r = decompile(wax, w2, tmp / "s3.wax", xflags)
        obs["fixpoint"] = ("ok" if (tmp / "s3.wax").read_bytes() == text else "differs") if r.returncode == 0 else "decompile-error"
    r = decompile(wax, w1, tmp / "sf.wax", [*xflags, "--faithful"])
    if r.returncode != 0:
        obs["faithful"] = "decompile-error: " + H.first_line(r.stderr)
    else:
        r = compile_wax(wax, tmp / "sf.wax", tmp / "sf.wasm", xflags)
        obs["faithful"] = level(wt, first, (tmp / "sf.wasm").read_bytes(), tmp) if r.returncode == 0 else "compile-error: " + H.first_line(r.stderr)
    return obs


SOURCE_WANT = {"roundtrip": "bytes", "faithful": "bytes", "names": "ok", "custom": "ok", "fixpoint": "ok"}


def source_problems(key, obs, limits):
    p = []
    for k, want in SOURCE_WANT.items():
        got = obs.get(k, "missing")
        lim = limits.get((key, k))
        if lim is None and got != want:
            p.append(f"{k}: expected {want}, got {got} (declare it in sources.toml with a reason)")
        if lim is not None and got == want:
            p.append(f"{k}: limit declared in sources.toml but the check passes; remove it")
    return p


def cmd_sources(args):
    wax, wt = H.reference_tools()
    limits = source_limits()
    rec_path = HERE / "sources.json"
    failures, new = [], {}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        for d, meta in H.load_families():
            for c in meta["case"]:
                if c["expect"] != "accept":
                    continue
                key = f"{d.name}/{c['file']}"
                obs = observe_source(wax, wt, d, c, tmp)
                new[key] = obs
                failures += [f"{key}: {x}" for x in source_problems(key, obs, limits)]
    used = {k for k, _ in limits}
    failures += [f"sources.toml names unknown case {k}" for k in sorted(used - set(new))]
    if args.update:
        rec_path.write_text(json.dumps(new, indent=1, sort_keys=True) + "\n")
    else:
        recorded = json.loads(rec_path.read_text())
        for k in sorted(set(recorded) | set(new)):
            if recorded.get(k) != new.get(k):
                failures.append(f"{k}: record committed {recorded.get(k)!r}, observed {new.get(k)!r}")
    for f in failures:
        print("FAIL", f)
    print(f"{len(new)} source cases, {len(failures)} problems")
    return 1 if failures else 0


# ---------------------------------------------------------------------------------------------
# Candidate: another decompiler (and compiler), on the binary direction, cross-checked.

CANDIDATE_CHECKS = ("decompile", "self", "cross_ref", "cross_cand", "names", "validate")


def cmd_candidate(args):
    wax, wt = H.reference_tools()
    exe = str(pathlib.Path(args.compiler).resolve())
    xfail = H.load_xfail_for(args.xfail, CANDIDATE_CHECKS)
    counts = {"pass": 0, "xfail": 0, "fail": 0, "xpass": 0, "unchecked": 0}
    problems, used = [], set()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        for d, meta in load(args.family):
            rec = json.loads((d / "baseline.json").read_text())
            for c in meta["case"]:
                tag = f"{d.name}/{c['file']}"
                res = candidate_case(exe, wax, wt, d, c, rec[c["file"]], tmp)
                H.tally(tag, res, CANDIDATE_CHECKS, xfail, used, counts, problems)
    problems += [f"STALE xfail entry {k[0]} {k[1]}" for k in sorted(set(xfail) - used)]
    for p in problems:
        print(p)
    print(" ".join(f"{k}={v}" for k, v in counts.items()))
    return 1 if problems else 0


def candidate_case(exe, wax, wt, d, c, rec, tmp):
    """{check: None | message | H.NA}. Levels are judged against the input, never against the
    reference's output; a candidate must reach at least the level the reference reached."""
    inp = input_bytes(wt, d, c, tmp)
    ip = tmp / "in.wasm"
    ip.write_bytes(inp)
    args = c.get("args", [])
    xflags = [a for i, a in enumerate(args) if a == "-X" or (i and args[i - 1] == "-X")]
    res = {}
    cw = tmp / "cand.wax"
    r = decompile(exe, ip, cw, args)
    ref_ok = rec["exit"] == 0
    if (r.returncode == 0) != ref_ok:
        res["decompile"] = f"reference {'decompiles' if ref_ok else 'rejects'}, candidate exited {r.returncode}: {H.first_line(r.stderr)}"
        return res
    res["decompile"] = None
    if not ref_ok:
        return res
    want = rec["roundtrip"]

    def judged(out_path, r):
        if r.returncode != 0:
            return "compile failed: " + H.first_line(r.stderr)
        got = level(wt, inp, out_path.read_bytes(), tmp)
        return None if at_least(got, want) else f"level {got}, reference reached {want}"

    sw, xr, rx = tmp / "cand.self.wasm", tmp / "cand.ref.wasm", tmp / "ref.cand.wasm"
    r = compile_wax(exe, cw, sw, xflags)
    res["self"] = judged(sw, r)
    # The candidate's Wax, compiled by the reference: the decompiler's output is ordinary Wax.
    res["cross_ref"] = judged(xr, compile_wax(wax, cw, xr, xflags))
    # The reference's Wax, compiled by the candidate: the candidate compiles what upstream prints.
    rw = tmp / "ref.wax"
    decompile(wax, ip, rw, args)
    res["cross_cand"] = judged(rx, compile_wax(exe, rw, rx, xflags))
    if r.returncode == 0:
        got = names_check(inp, sw.read_bytes())
        res["names"] = None if got == "ok" or rec["names"] != "ok" else f"names {got}"
        v = H.wt_validate(wt, sw, c.get("features"))
        res["validate"] = None if v == "ok" or rec["validate"] != "ok" else f"wasm-tools validate: {v}"
    else:
        res["names"] = res["validate"] = H.NA
    return res


# ---------------------------------------------------------------------------------------------
# Self test and report.


def cmd_selftest(_args):
    n = 0
    for d, meta in load(None):
        rec = json.loads((d / "baseline.json").read_text())
        for c in meta["case"]:
            obs = rec[c["file"]]
            if expect_problems(c, obs):
                print(f"FAIL selftest: {d.name}/{c['file']} breaks its expectation")
                return 1
            if c["expect"] == "accept":
                for k in CHECKS:
                    alt = dict(obs, **{k: "differs: section ids 10" if obs[k] in LEVELS + ("ok",) else "bytes" if k in ("roundtrip", "faithful") else "ok"})
                    if not expect_problems(c, alt):
                        print(f"FAIL selftest: altered {k} of {d.name}/{c['file']} not detected")
                        return 1
            alt = dict(obs, exit=0 if obs["exit"] else 128)
            if not expect_problems(c, alt):
                print(f"FAIL selftest: flipped decompile outcome of {d.name}/{c['file']} not detected")
                return 1
            n += 1
    limits = source_limits()
    srcs = json.loads((HERE / "sources.json").read_text())
    for key, obs in srcs.items():
        if source_problems(key, obs, limits):
            print(f"FAIL selftest: source record {key} breaks sources.toml")
            return 1
        for k in SOURCE_WANT:
            alt = dict(obs, **{k: "differs: x" if obs.get(k) == SOURCE_WANT[k] else SOURCE_WANT[k]})
            if not source_problems(key, alt, limits):
                print(f"FAIL selftest: altered source {k} of {key} not detected")
                return 1
    # Names: a renamed function is a lost name; an added name is not.
    sec = bytes([1, 6, 1, 0, 3]) + b"foo"
    assert parse_names(sec) == {("func", 0): "foo"}
    print(f"selftest ok: {n} binary cases, {len(srcs)} source cases")
    return 0


DOC = H.REPO / "docs/projects/wasm-wax-decompile.md"


def report_text():
    rows = ["| family | title | inputs | decompiled | bytes | normalized | differs (declared) |",
            "|---|---|---|---|---|---|---|"]
    lim = ["| case | check | reason |", "|---|---|---|"]
    tot = [0] * 5
    for d, meta in load(None):
        rec = json.loads((d / "baseline.json").read_text())
        k = [len(meta["case"]), 0, 0, 0, 0]
        for c in meta["case"]:
            o = rec[c["file"]]
            if o["exit"] == 0:
                k[1] += 1
                k[{"bytes": 2, "normalized": 3}.get(o["roundtrip"], 4)] += 1
            for ch in CHECKS:
                if str(c.get(ch, "")).startswith("limit: "):
                    lim.append(f"| `{d.name}/{c['file']}` | {ch} | {c[ch][7:]} |")
        tot = [a + b for a, b in zip(tot, k)]
        rows.append(f"| {d.name} | {meta['title']} | " + " | ".join(map(str, k)) + " |")
    rows.append("| **total** | | " + " | ".join(f"**{x}**" for x in tot) + " |")
    srcs = json.loads((HERE / "sources.json").read_text())
    s = {}
    for o in srcs.values():
        for ch in SOURCE_WANT:
            v = o.get(ch, "missing")
            v = v if v in ("bytes", "normalized", "ok") else v.split(":")[0]
            s.setdefault(ch, {}).setdefault(v, 0)
            s[ch][v] += 1
    srows = ["| check | outcomes over the accepted source cases |", "|---|---|"]
    for ch in SOURCE_WANT:
        srows.append(f"| {ch} | " + ", ".join(f"{v}: {n}" for v, n in sorted(s.get(ch, {}).items())) + " |")
    slim = ["| check | cases | reason |", "|---|---|---|"]
    for e in tomllib.loads((HERE / "sources.toml").read_text()).get("limit", []):
        slim.append(f"| {e['check']} | {len(e['cases'])} | {e['reason']} |")
    return "\n".join([H.BEGIN, "", "Binary direction:", "", *rows, "", "Declared limits (binary direction):", "", *lim, "",
                      f"Source direction ({len(srcs)} accepted cases of tests/wax-full/cases):", "", *srows, "",
                      "Declared limits (source direction, sources.toml):", "", *slim, "", H.END])


def cmd_report(args):
    text = report_text()
    doc = DOC.read_text()
    i, j = doc.find(H.BEGIN), doc.find(H.END)
    if args.write:
        DOC.write_text(doc[:i] + text + doc[j + len(H.END):])
        return 0
    if not args.check:
        print(text)
        return 0
    if doc[i : j + len(H.END)] != text:
        print("FAIL: the report in docs/projects/wasm-wax-decompile.md is stale (decompile.py report --write)")
        return 1
    print("report ok")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("lint")
    sub.add_parser("selftest")
    b = sub.add_parser("baseline")
    b.add_argument("--update", action="store_true")
    b.add_argument("--family", action="append")
    s = sub.add_parser("sources")
    s.add_argument("--update", action="store_true")
    c = sub.add_parser("candidate")
    c.add_argument("--compiler", required=True)
    c.add_argument("--xfail")
    c.add_argument("--family", action="append")
    r = sub.add_parser("report")
    r.add_argument("--check", action="store_true")
    r.add_argument("--write", action="store_true")
    a = ap.parse_args()
    try:
        return {"lint": cmd_lint, "selftest": cmd_selftest, "baseline": cmd_baseline, "sources": cmd_sources,
                "candidate": cmd_candidate, "report": cmd_report}[a.cmd](a)
    except (H.ToolError, H.LintError) as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
