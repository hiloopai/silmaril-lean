"""Conformance harness for Wax 0.3.0 (https://github.com/ocsigen/wax, tag v0.3.0).

Usage: python3 -I tests/wax-full/harness.py COMMAND [OPTIONS]

  fetch                 download the pinned reference `wax` release binary into the tool cache
                        (SHA-256 checked). wasm-tools comes from tools/wasm-tools/tests/fetch-pins.sh.
  lint                  check the corpus: every case file is declared in its family's
                        family.toml and every declared file exists, the fields are well formed, every
                        required family is present.
  baseline [--update] [--family F]
                        run the pinned reference compiler and the pinned wasm-tools on every case and
                        compare each observation with the committed record (cases/*/baseline.json)
                        and with the expectations of family.toml. --update rewrites the records
                        (the expectations of family.toml are still enforced).
  candidate --compiler EXE [--xfail FILE] [--wat] [--family F]
                        run another compiler that takes the reference command line
                        (`EXE INPUT.wax -o OUT.wasm [-f wat] [-D ..] [-X ..]`) and compare it with the
                        committed record of the reference. Every expected failure must be listed in
                        the --xfail file; a listed check that passes is an error (XPASS).
  selftest              check that the comparison detects altered records and expectations.
  report [--check|--write]
                        print the coverage tables of docs/projects/wasm-wax-conformance.md, check
                        that the doc's generated block is current, or rewrite it.

The pinned tools are run by absolute path (never through PATH). A missing or mismatched tool is a
hard error (exit 2), never a skip. See docs/projects/wasm-wax-conformance.md.
"""

import argparse
import contextlib
import copy
import hashlib
import io
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib
import urllib.request
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent.parent
CASES = ROOT / "cases"

# ---------------------------------------------------------------------------------------------
# Pins.

WAX_VERSION = "0.3.0"
WAX_COMMIT = "a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047"
WAX_URL = "https://github.com/ocsigen/wax/releases/download/v0.3.0/wax-linux-x86_64"
# The release's SHA256SUMS entry for wax-linux-x86_64.
WAX_SHA256 = "b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed"

SIL_TOOLS = pathlib.Path(os.environ.get("SIL_TOOLS", pathlib.Path.home() / ".cache/silmaril-tools"))
WAX_EXE = SIL_TOOLS / f"wax-{WAX_VERSION}" / "wax"


def wasm_tools_pin():
    """wasm-tools version and binary SHA-256, read from the repository's single pin file."""
    text = (REPO / "tools/wasm-tools/tests/pins.sh").read_text()
    version = re.search(r"^WT_VERSION=(\S+)$", text, re.M).group(1)
    sha = re.search(r"^WT_UPSTREAM_SHA256=(\S+)$", text, re.M).group(1)
    return version, sha, SIL_TOOLS / f"wasm-tools-{version}" / "wasm-tools"


class ToolError(Exception):
    pass


def sha256_file(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def require_tool(path, sha, how):
    if not path.is_file() or not os.access(path, os.X_OK):
        raise ToolError(f"missing {path}: run {how}")
    got = sha256_file(path)
    if got != sha:
        raise ToolError(f"{path} has SHA-256 {got}, want {sha}")
    return str(path)


def reference_tools():
    wax = require_tool(WAX_EXE, WAX_SHA256, "python3 -I tests/wax-full/harness.py fetch")
    _, wt_sha, wt = wasm_tools_pin()
    wt = require_tool(wt, wt_sha, "tools/wasm-tools/tests/fetch-pins.sh wasm-tools")
    return wax, wt


def cmd_fetch(_args):
    if WAX_EXE.is_file() and sha256_file(WAX_EXE) == WAX_SHA256:
        print(f"ok {WAX_EXE}")
        return 0
    with tempfile.TemporaryDirectory() as tmp:
        dest = pathlib.Path(tmp) / "wax"
        with urllib.request.urlopen(WAX_URL) as r:
            dest.write_bytes(r.read())
        got = sha256_file(dest)
        if got != WAX_SHA256:
            raise ToolError(f"downloaded wax has SHA-256 {got}, want {WAX_SHA256}")
        WAX_EXE.parent.mkdir(parents=True, exist_ok=True)
        WAX_EXE.write_bytes(dest.read_bytes())
        WAX_EXE.chmod(0o755)
    print(f"installed {WAX_EXE}")
    return 0


# ---------------------------------------------------------------------------------------------
# Wasm binary helpers.


def leb(data, pos):
    result, shift = 0, 0
    while True:
        byte = data[pos]
        pos += 1
        result |= (byte & 0x7F) << shift
        shift += 7
        if byte < 0x80:
            return result, pos


def sections(data):
    """(id, start, end, payload_start) of every section; raises on a malformed header."""
    if data[:8] != b"\x00asm\x01\x00\x00\x00":
        raise ValueError("not a core module (bad magic or version)")
    out, pos = [], 8
    while pos < len(data):
        sid = data[pos]
        size, body = leb(data, pos + 1)
        end = body + size
        if end > len(data):
            raise ValueError("section runs past the end")
        out.append((sid, pos, end, body))
        pos = end
    return out


def section_diff(a, b):
    """The ids of the non-custom sections that differ between two modules, as a short string."""
    def by_id(data):
        out = {}
        for sid, start, end, _ in sections(data):
            if sid != 0:
                out.setdefault(sid, []).append(data[start:end])
        return out
    x, y = by_id(a), by_id(b)
    ids = sorted(i for i in set(x) | set(y) if x.get(i) != y.get(i))
    return "differs: section ids " + ",".join(map(str, ids))


# ---------------------------------------------------------------------------------------------
# A separate observation, never a check: WAT that reassembles to the candidate's module minus a
# DataCount section. The exact `wat` check is unchanged; this only records, apart from it, the
# cases where the one difference is a DataCount section that wasm-tools does not write because
# no instruction needs it (WAT has no syntax to ask for one).

DATACOUNT_OBS = "wat_datacount_normalized"


def u32_at(data, pos, end):
    """(value, next) for a u32 LEB128 of at most 5 bytes inside [pos, end), or None."""
    value = 0
    for i in range(5):
        if pos + i >= end:
            return None
        byte = data[pos + i]
        if i == 4 and byte & 0x70:  # beyond 32 bits, or a sixth byte
            return None
        value |= (byte & 0x7F) << (7 * i)
        if byte < 0x80:
            return value, pos + i + 1
    return None


def may_use_data_index(code):
    """Whether the bytes could contain `memory.init` or `data.drop`: the prefix 0xFC followed by
    sub-opcode 8 or 9 as a u32 LEB128 of any length. Every such instruction has this pattern at its
    first byte, and every position is scanned, so none is missed. A match elsewhere (inside an
    immediate) only makes the observation not hold: the scan can refuse, never accept wrongly."""
    for i, byte in enumerate(code):
        if byte == 0xFC:
            r = u32_at(code, i + 1, len(code))
            if r is not None and r[0] in (8, 9):
                return True
    return False


def strict_sections(data):
    """(id, start, end, payload_start) of every section, with each size read as a Wasm u32
    (`u32_at`: at most 5 bytes, value below 2^32) and every section inside the module; None when
    the magic, version, any size or any boundary is malformed. Stricter than `sections`, whose
    `leb` bounds neither the length of a size nor its value."""
    if data[:8] != b"\x00asm\x01\x00\x00\x00":
        return None
    out, pos = [], 8
    while pos < len(data):
        r = u32_at(data, pos + 1, len(data))
        if r is None:
            return None
        size, body = r
        if body + size > len(data):
            return None
        out.append((data[pos], pos, body + size, body))
        pos = body + size
    return out


def datacount_observation(cand, back, validates):
    """'holds', or 'no: <reason>'. It holds only when all of these hold:
    - both modules have strict section framing (`strict_sections`): magic and version, every
      section size a u32 of at most 5 bytes, every section inside the module;
    - the candidate has exactly one DataCount section (id 12), whose payload is exactly one u32
      equal to the count of its single data section (id 11), and the reassembled module has none;
    - every other non-custom section is byte-identical, in the same order;
    - no code section may use a data index (`may_use_data_index`);
    - the candidate without its DataCount section validates (`validates(bytes)`)."""
    cs, bs = strict_sections(cand), strict_sections(back)
    if cs is None or bs is None:
        return f"no: malformed section framing in the {'candidate' if cs is None else 'reassembled module'}"
    if any(sid == 12 for sid, *_ in bs):
        return "no: the reassembled module has a DataCount section"
    dcs = [x for x in cs if x[0] == 12]
    if len(dcs) != 1:
        return f"no: {len(dcs)} DataCount sections in the candidate"
    _, dstart, dend, dbody = dcs[0]
    r = u32_at(cand, dbody, dend)
    if r is None or r[1] != dend:
        return "no: malformed DataCount payload"
    datas = [x for x in cs if x[0] == 11]
    if len(datas) != 1:
        return f"no: {len(datas)} data sections in the candidate"
    n = u32_at(cand, datas[0][3], datas[0][2])
    if n is None or n[0] != r[0]:
        return "no: DataCount differs from the data section's count"
    rest = [cand[a:b] for sid, a, b, _ in cs if sid not in (0, 12)]
    if rest != [back[a:b] for sid, a, b, _ in bs if sid != 0]:
        return "no: other sections differ"
    if any(may_use_data_index(cand[body:end]) for sid, _, end, body in cs if sid == 10):
        return "no: a code section may use a data index"
    if not validates(cand[:dstart] + cand[dend:]):
        return "no: the module without its DataCount section does not validate"
    return "holds"


def same_core(a, b):
    """'ok' when two modules have the same non-custom sections, else which section ids differ."""
    return "ok" if split_custom(a)[0] == split_custom(b)[0] else section_diff(a, b)


def hint_sections(custom):
    return [c for c in custom if CUSTOM_POLICY.get(c[0]) == "hint"]


def split_custom(data):
    """The module without its custom sections, and [name, sha256] of each custom section."""
    core, custom = bytearray(data[:8]), []
    for sid, start, end, body in sections(data):
        if sid == 0:
            n, p = leb(data, body)
            name = data[p : p + n].decode("utf-8")
            custom.append([name, hashlib.sha256(data[p + n : end]).hexdigest()])
        else:
            core += data[start:end]
    return bytes(core), custom


# Custom sections the reference may emit, by policy (docs/projects/wasm-wax-conformance.md).
#   informational: no effect on validation or execution; a candidate may omit or vary it.
#   hint: metadata that engines may use (branch / compilation hints); a candidate must emit a
#         section of the same name, its contents are compared only with --strict-metadata.
CUSTOM_POLICY = {
    "name": "informational",
    "sourceMappingURL": "informational",
    "target_features": "informational",
    "metadata.code.branch_hint": "hint",
    "metadata.code.compilation_priority": "hint",
    "metadata.code.instr_freq": "hint",
    "metadata.code.call_targets": "hint",
}

# ---------------------------------------------------------------------------------------------
# Corpus.

REQUIRED_FAMILIES = [
    "lexical",
    "utf8",
    "literals",
    "locals-globals",
    "operators",
    "control",
    "functions",
    "gc",
    "strings",
    "memory-data",
    "tables-elem",
    "exceptions",
    "stack-switching",
    "simd",
    "threads-wide",
    "conditional",
    "hints-metadata",
    "custom-descriptors",
]

BLOCKED = "blocked by "  # a check that could not run because the named earlier check failed
CHECK_FIELDS = ("validate", "wat", "wat_metadata", "wat_self", "wat_sugar", "wax_fmt")
CASE_KEYS = {"file", "expect", "intended", "args", "features", "wat_features", "error", "covers", "note"} | set(CHECK_FIELDS)


class LintError(Exception):
    pass


def load_families(only=None):
    fams = []
    for d in sorted(p for p in CASES.iterdir() if p.is_dir()):
        if only and d.name not in only:
            continue
        meta_path = d / "family.toml"
        if not meta_path.is_file():
            raise LintError(f"{d.name}: no family.toml")
        meta = tomllib.loads(meta_path.read_text())
        fams.append((d, meta))
    if only:
        missing = set(only) - {d.name for d, _ in fams}
        if missing:
            raise LintError(f"unknown families: {sorted(missing)}")
    return fams


def lint_case(fam, case):
    where = f"{fam}/{case.get('file', '?')}"
    unknown = set(case) - CASE_KEYS
    if unknown:
        raise LintError(f"{where}: unknown keys {sorted(unknown)}")
    if not isinstance(case.get("file"), str) or not case["file"].endswith(".wax"):
        raise LintError(f"{where}: file must name a .wax file")
    if case.get("expect") not in ("accept", "reject", "crash"):
        raise LintError(f"{where}: expect must be accept, reject or crash")
    if not case.get("covers"):
        raise LintError(f"{where}: covers must list at least one feature tag")
    if not str(case.get("note", "")).strip():
        raise LintError(f"{where}: note is required")
    args = case.get("args", [])
    if not all(isinstance(a, str) for a in args):
        raise LintError(f"{where}: args must be strings")
    for a in args:
        if a in ("-o", "-f", "-i", "--output", "--format", "-W", "--warn") or a.startswith("--debug"):
            raise LintError(f"{where}: args may only set -D/-X style options, not {a}")
    if (case["expect"] == "crash") != ("intended" in case) or case.get("intended", "accept") not in ("accept", "reject"):
        raise LintError(f"{where}: a crash case, and only a crash case, states intended = accept or reject")
    if case["expect"] in ("reject", "crash"):
        if "wat_features" in case:
            raise LintError(f"{where}: a rejected case has no WAT, remove wat_features")
        if not case.get("error"):
            raise LintError(f"{where}: a rejected case needs the expected diagnostic substring (error)")
        bad = [k for k in CHECK_FIELDS if k in case]
        if bad:
            raise LintError(f"{where}: a rejected case has no output checks, remove {bad}")
    else:
        if "error" in case:
            raise LintError(f"{where}: an accepted case has no error")
        wf = case.get("wat_features", [])
        if not isinstance(wf, list) or not all(isinstance(f, str) and re.match(r"^[a-z0-9-]+$", f) for f in wf):
            raise LintError(f"{where}: wat_features must list feature names as -X spells them")
        for k in CHECK_FIELDS:
            v = case.get(k, "ok")
            if not (v == "ok" or (isinstance(v, str) and re.match(r"^limit: \S", v))):
                raise LintError(f"{where}: {k} must be 'ok' or 'limit: <reason>'")


def cmd_lint(_args):
    fams = load_families()
    names = {d.name for d, _ in fams}
    missing = [f for f in REQUIRED_FAMILIES if f not in names]
    if missing:
        raise LintError(f"required families missing: {missing}")
    extra = sorted(names - set(REQUIRED_FAMILIES))
    if extra:
        raise LintError(f"families not in REQUIRED_FAMILIES: {extra}")
    total = 0
    for d, meta in fams:
        if not str(meta.get("title", "")).strip() or not str(meta.get("scope", "")).strip():
            raise LintError(f"{d.name}: family.toml needs title and scope")
        cases = meta.get("case", [])
        files = [c.get("file") for c in cases]
        if len(set(files)) != len(files):
            raise LintError(f"{d.name}: a file is declared twice")
        on_disk = {p.name for p in d.glob("*.wax")}
        if on_disk - set(files):
            raise LintError(f"{d.name}: undeclared case files {sorted(on_disk - set(files))}")
        if set(files) - on_disk:
            raise LintError(f"{d.name}: declared but missing {sorted(set(files) - on_disk)}")
        for c in cases:
            lint_case(d.name, c)
        kinds = {c["expect"] for c in cases}
        if not {"accept", "reject"} <= kinds:
            raise LintError(f"{d.name}: every family needs accepted and rejected cases")
        rec = d / "baseline.json"
        if rec.is_file():
            recorded = set(json.loads(rec.read_text()))
            if recorded != set(files):
                raise LintError(f"{d.name}: baseline.json cases differ from family.toml (rerun baseline --update)")
        else:
            raise LintError(f"{d.name}: no baseline.json (run baseline --update --family {d.name})")
        total += len(cases)
    print(f"lint ok: {len(fams)} families, {total} cases")
    return 0


# ---------------------------------------------------------------------------------------------
# Observation.


def run(argv, **kw):
    return subprocess.run(argv, capture_output=True, timeout=60, **kw)


def first_line(b):
    s = b.decode("utf-8", "replace").strip()
    return s.splitlines()[0] if s else ""


def short_diag(stderr, case_path):
    """The first error message of a `--error-format=short` diagnostic, without its location."""
    lines = stderr.decode("utf-8", "replace").splitlines()
    for i, line in enumerate(lines):  # an internal error: the exception, on the next line
        if line.startswith("wax: internal error") and i + 1 < len(lines):
            return "internal error: " + lines[i + 1].strip()
    for line in lines:
        m = re.match(r"^.*?:\d+:\d+: error: (.*)$", line)
        if m:
            return m.group(1)
    return first_line(stderr)


def wt_validate(wt, path, features):
    argv = [wt, "validate", str(path)]
    if features:
        argv[2:2] = ["--features", features]
    # Parallelize across cases, not across functions in each tiny module.
    # Only set the validator's default; respect an explicit Rayon setting.
    r = run(argv, env={"RAYON_NUM_THREADS": "1", **os.environ})
    if r.returncode == 0:
        return "ok"
    # The first error line: wasm-tools may log warnings (e.g. about DWARF) before it.
    lines = r.stderr.decode("utf-8", "replace").splitlines()
    errs = [l for l in lines if l.startswith("error")]
    return "fail: " + (errs[0].strip() if errs else first_line(r.stderr))


def recompile(wax, text, out, flags, data):
    """Compile a text file with the reference; 'ok' when its non-custom sections equal data's."""
    p = run([wax, str(text), "-o", str(out), "--color=never", *flags])
    if p.returncode != 0:
        return "compile-error: " + first_line(p.stderr)
    return same_core(out.read_bytes(), data)


def observe_reference(wax, wt, fam_dir, case, tmp):
    """Everything the record holds about one case, from the reference compiler."""
    src = fam_dir / case["file"]
    args = case.get("args", [])
    stem = tmp / case["file"][:-4]
    out = stem.with_suffix(".wasm")
    r = run([wax, str(src), "-o", str(out), "--color=never", "--error-format=short", *args])
    obs = {"exit": r.returncode}
    if r.returncode != 0:
        obs["diagnostic"] = short_diag(r.stderr, src)
        return obs
    data = out.read_bytes()
    core, custom = split_custom(data)
    obs["core_sha256"] = hashlib.sha256(core).hexdigest()
    obs["core_bytes"] = len(core)
    obs["custom"] = custom
    obs["validate"] = wt_validate(wt, out, case.get("features"))
    wat_x = [a for f in case.get("wat_features", []) for a in ("-X", f)]
    # WAT text, desugared to plain WebAssembly text: read back by wasm-tools and by the reference.
    wat = stem.with_suffix(".wat")
    r = run([wax, str(src), "-f", "wat", "--desugar", "-o", str(wat), "--color=never", *args])
    if r.returncode != 0:
        obs["wat"] = "print-error: " + first_line(r.stderr)
        obs["wat_metadata"] = obs["wat_self"] = BLOCKED + "wat"
    else:
        back = stem.with_suffix(".tools.wasm")
        p = run([wt, "parse", str(wat), "-o", str(back)])
        if p.returncode != 0:
            obs["wat"] = "parse-error: " + first_line(p.stderr)
            obs["wat_metadata"] = BLOCKED + "wat"
        else:
            back_data = back.read_bytes()
            obs["wat"] = same_core(back_data, data)
            # Hint metadata through the independent text parser: the hint sections it writes back.
            got, want = hint_sections(split_custom(back_data)[1]), hint_sections(custom)
            if got == want:
                obs["wat_metadata"] = "ok"
            else:
                obs["wat_metadata"] = f"hint sections {[n for n, _ in got]}, want {[n for n, _ in want]}"
                if [n for n, _ in got] == [n for n, _ in want]:
                    obs["wat_metadata"] += " (contents differ)"
        # The WAT carries no -X flags, and --desugar strips a `(@feature ...)` declaration, so the
        # features the WAT needs are named per case (wat_features) and passed as exactly those -X.
        obs["wat_self"] = recompile(wax, wat, stem.with_suffix(".self.wasm"), wat_x, data)
    # WAT text with the Wax annotations kept ((@string ...), (@char ...), conditionals resolved by
    # -D), read back by the reference only: no other tool knows these annotations.
    sugar = stem.with_suffix(".sugar.wat")
    r = run([wax, str(src), "-f", "wat", "-o", str(sugar), "--color=never", *args])
    if r.returncode != 0:
        obs["wat_sugar"] = "print-error: " + first_line(r.stderr)
    else:
        obs["wat_sugar"] = recompile(wax, sugar, stem.with_suffix(".sugar.wasm"), wat_x, data)
    # Wax formatting round trip: print as Wax (after -D/-X specialisation) and compile again.
    fmt = stem.with_suffix(".fmt.wax")
    r = run([wax, str(src), "-f", "wax", "-o", str(fmt), "--color=never", *args])
    if r.returncode != 0:
        obs["wax_fmt"] = "print-error: " + first_line(r.stderr)
    else:
        obs["wax_fmt"] = recompile(wax, fmt, stem.with_suffix(".fmt.wasm"), args, data)
    return obs


def expectation_problems(case, obs):
    """Disagreements between family.toml and an observation of the reference."""
    probs = []
    accepted = obs["exit"] == 0
    if case["expect"] == "accept":
        if not accepted:
            return [f"expected accept, reference exited {obs['exit']}: {obs.get('diagnostic', '')}"]
        for k in CHECK_FIELDS:
            want, got = case.get(k, "ok"), obs[k]
            if got.startswith(BLOCKED):  # not run: an earlier check failed, it must be declared
                blocker = got[len(BLOCKED):]
                if case.get(blocker, "ok") == "ok":
                    probs.append(f"{k}: {got}, but {blocker} has no declared limit")
                if want != "ok":
                    probs.append(f"{k}: not run ({got}); declare the limit on {blocker} only")
                continue
            if want == "ok" and got != "ok":
                probs.append(f"{k}: expected ok, got {got}")
            if want != "ok" and got == "ok":
                probs.append(f"{k}: declared '{want}' but the check passes; remove the limit")
        for name, _ in obs["custom"]:
            if name not in CUSTOM_POLICY:
                probs.append(f"custom section {name!r} has no policy in CUSTOM_POLICY")
    elif case["expect"] == "crash":
        # A documented reference defect: an internal error (exit 125) where a diagnostic is due.
        # A candidate must reject the input; see docs/projects/wasm-wax-conformance.md.
        if obs["exit"] != 125:
            return [f"expected the recorded reference crash (exit 125), reference exited {obs['exit']}"]
        if case["error"] not in obs.get("diagnostic", ""):
            probs.append(f"crash message {obs.get('diagnostic', '')!r} lacks {case['error']!r}")
    else:
        if accepted:
            return ["expected reject, reference accepted"]
        if obs["exit"] != 128:
            probs.append(f"expected a rejection (exit 128), reference exited {obs['exit']}")
        if case["error"] not in obs.get("diagnostic", ""):
            probs.append(f"diagnostic {obs.get('diagnostic', '')!r} lacks {case['error']!r}")
    return probs


def compare_records(recorded, obs):
    probs = []
    for k in sorted(set(recorded) | set(obs)):
        if recorded.get(k) != obs.get(k):
            probs.append(f"record {k}: committed {recorded.get(k)!r}, observed {obs.get(k)!r}")
    return probs


def case_pool():
    # Each worker waits for one external tool at a time. Bound the number of
    # live compilers even on large hosts running other check groups in parallel.
    return ThreadPoolExecutor(max_workers=4)


def case_results(pool, cases, check, *family):
    """Overlap tool invocations, but report and tally in declaration order."""
    def run_case(case):
        # Compilers reuse output names (e.g. cand.wasm) even within a family.
        with tempfile.TemporaryDirectory() as tmp:
            return case, check(*family, case, pathlib.Path(tmp))

    return pool.map(run_case, cases)


def cmd_baseline(args):
    wax, wt = reference_tools()
    fams = load_families(args.family)
    failures, n = [], 0

    def observe(d, case, tmp):
        lint_case(d.name, case)
        return observe_reference(wax, wt, d, case, tmp)

    with case_pool() as pool:
        for d, meta in fams:
            rec_path = d / "baseline.json"
            recorded = json.loads(rec_path.read_text()) if rec_path.is_file() else {}
            new = {}
            for case, obs in case_results(pool, meta.get("case", []), observe, d):
                new[case["file"]] = obs
                probs = expectation_problems(case, obs)
                if not args.update:
                    if case["file"] not in recorded:
                        probs.append("not in baseline.json")
                    else:
                        probs += compare_records(recorded[case["file"]], obs)
                n += 1
                tag = f"{d.name}/{case['file']}"
                if probs:
                    failures += [f"{tag}: {p}" for p in probs]
                    print(f"FAIL {tag}")
                else:
                    print(f"ok   {tag} ({case['expect']})")
            if args.update:
                rec_path.write_text(json.dumps(new, indent=1, sort_keys=True, ensure_ascii=True) + "\n")
            elif set(recorded) - set(new):
                failures.append(f"{d.name}: baseline.json has stale cases {sorted(set(recorded) - set(new))}")
    for f in failures:
        print("FAIL", f)
    print(f"{n} cases, {len(failures)} problems")
    return 1 if failures else 0


# ---------------------------------------------------------------------------------------------
# Candidate compiler.


def load_xfail_for(path, checks):
    """`family/file CHECK reason` lines; CHECK is one of checks or `*`."""
    out = {}
    if not path:
        return out
    for i, line in enumerate(pathlib.Path(path).read_text().splitlines(), 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split(None, 2)
        if len(parts) < 3:
            raise LintError(f"{path}:{i}: want 'family/file CHECK reason'")
        if parts[1] not in tuple(checks) + ("*",):
            raise LintError(f"{path}:{i}: unknown check {parts[1]}")
        out[(parts[0], parts[1])] = parts[2]
    return out


def load_xfail(path):
    return load_xfail_for(path, CANDIDATE_CHECKS)


def tally(tag, res, checks, xfail, used, counts, problems):
    """Count one case's candidate results against the expected-failure list."""
    for check in checks:
        key = (tag, check) if (tag, check) in xfail else (tag, "*")
        listed = key in xfail
        if listed:
            used.add(key)
        if check not in res:  # not reached: an earlier check failed
            continue
        msg = res[check]
        if msg == NA:
            counts["unchecked"] += 1
            if listed:
                problems.append(f"XFAIL-NA {tag} {check}: listed, but there is nothing to compare")
        elif msg is None and listed:
            counts["xpass"] += 1
            problems.append(f"XPASS {tag} {check}: listed as expected failure ({xfail[key]})")
        elif msg is None:
            counts["pass"] += 1
        elif listed:
            counts["xfail"] += 1
            print(f"xfail {tag} {check}: {msg}")
        else:
            counts["fail"] += 1
            problems.append(f"FAIL {tag} {check}: {msg}")


def case_class(before, after):
    """The per-family class of one tested case, from the check counts before and after `tally`.

    `partly-unchecked`: at least one check is unchecked (a recorded reference crash, nothing to
    compare). Its other checks may still have failed or be expected failures; those stay in the
    check-level counts. `agree`: every check the case reached passed. `disagree`: otherwise (a
    failure, an expected failure or an XPASS). Unchecked checks and expected failures are never
    counted as agreement."""
    if after["unchecked"] > before["unchecked"]:
        return "partly-unchecked"
    if all(after[k] == before[k] for k in ("fail", "xfail", "xpass")):
        return "agree"
    return "disagree"


CANDIDATE_CHECKS = ("accept", "core", "metadata", "validate", "wat")
NA = "n/a"  # no reference output to compare with (a recorded reference crash)
UNSUPPORTED = "unsupported"  # the candidate declined the input as outside its profile


def candidate_checks(exe, wt, d, case, rec, tmp, want_wat, wat_args, strict_metadata, unsupported=None,
                     observe_datacount=False):
    """{check: None (pass) | message (fail)} for one case, or {UNSUPPORTED: message} when the
    candidate declines the input as outside its profile (see --unsupported)."""
    src = d / case["file"]
    args = case.get("args", [])
    out = tmp / "cand.wasm"
    if out.exists():
        out.unlink()
    r = run([exe, str(src), "-o", str(out), *args])
    if r.returncode != 0 and unsupported is not None:
        text = r.stderr.decode("utf-8", "replace")
        m = unsupported.search(text)
        if m:  # declined, not judged: neither an agreeing rejection nor a failure
            line = next((l for l in text.splitlines() if unsupported.search(l)), m.group(0))
            return {UNSUPPORTED: line.strip()}
    res = {}
    # A recorded reference crash is judged by the outcome the language calls for (intended).
    ref_accept = rec["exit"] == 0 or (rec["exit"] == 125 and case.get("intended") == "accept")
    if (r.returncode == 0) != ref_accept:
        res["accept"] = f"expected {'accept' if ref_accept else 'reject'}, candidate exited {r.returncode}: {first_line(r.stderr)}"
        return res
    res["accept"] = None
    if not ref_accept:
        return res
    try:
        data = out.read_bytes()
        core, custom = split_custom(data)
    except (OSError, ValueError, IndexError) as e:
        res["core"] = f"unreadable output: {e}"
        return res
    if "core_sha256" not in rec:  # the reference crashed: no output to compare with
        res["core"] = res["metadata"] = res["wat"] = NA
        res["validate"] = None if wt_validate(wt, out, case.get("features")) == "ok" else "wasm-tools validate failed"
        return res
    res["core"] = None if hashlib.sha256(core).hexdigest() == rec["core_sha256"] else "semantic sections differ from the reference"
    names = {n for n, _ in custom}
    missing = [n for n, _ in rec["custom"] if CUSTOM_POLICY.get(n) == "hint" and n not in names]
    if strict_metadata:
        want = [c for c in rec["custom"] if CUSTOM_POLICY.get(c[0]) == "hint"]
        have = [c for c in custom if CUSTOM_POLICY.get(c[0]) == "hint"]
        res["metadata"] = None if want == have else f"hint sections differ: {have} vs {want}"
    else:
        res["metadata"] = f"missing hint sections {missing}" if missing else None
    v = wt_validate(wt, out, case.get("features"))
    want_v = case.get("validate", "ok")
    res["validate"] = None if (v == "ok") == (want_v == "ok") else f"wasm-tools validate: {v}"
    if want_wat:
        wat = tmp / "cand.wat"
        r = run([exe, str(src), "-f", "wat", *wat_args, "-o", str(wat), *args])
        if r.returncode != 0:
            res["wat"] = "printing WAT failed: " + first_line(r.stderr)
        else:
            back = tmp / "cand.back.wasm"
            p = run([wt, "parse", str(wat), "-o", str(back)])
            if p.returncode != 0:
                res["wat"] = "wasm-tools parse: " + first_line(p.stderr)
            else:
                back_bytes = back.read_bytes()
                res["wat"] = None if split_custom(back_bytes)[0] == core else "WAT reassembles to other sections"
                if observe_datacount and res["wat"] is not None:  # recorded apart; not a check, never a pass
                    def validates(b):
                        stripped = tmp / "cand.nodatacount.wasm"
                        stripped.write_bytes(b)
                        return wt_validate(wt, stripped, case.get("features")) == "ok"
                    res["obs:" + DATACOUNT_OBS] = datacount_observation(data, back_bytes, validates)
    return res


def cmd_candidate(args):
    _, wt = reference_tools()
    exe = str(pathlib.Path(args.compiler).resolve())
    if not os.access(exe, os.X_OK):
        raise ToolError(f"candidate {exe} is not executable")
    xfail = load_xfail(args.xfail)
    fams = load_families(args.family)
    unsupported = re.compile(args.unsupported, re.M) if args.unsupported else None
    counts = {"pass": 0, "xfail": 0, "fail": 0, "xpass": 0, "unchecked": 0}
    problems, used = [], set()
    profile = {}  # per case: "unsupported: <line>" or {check: "pass" | "xfail" | "fail: …"}
    fam_rows = []
    observed = []  # (case, outcome) of the DataCount observation; never part of the counts

    def check(d, rec, case, tmp):
        return candidate_checks(exe, wt, d, case, rec[case["file"]], tmp, args.wat, args.wat_arg or [],
                                args.strict_metadata, unsupported, args.observe_datacount)

    with case_pool() as pool:
        for d, meta in fams:
            rec = json.loads((d / "baseline.json").read_text())
            row = {"cases": 0, "unsupported": 0, "tested": 0, "agree": 0, "unchecked": 0}
            for case, res in case_results(pool, meta["case"], check, d, rec):
                tag = f"{d.name}/{case['file']}"
                checks = CANDIDATE_CHECKS if args.wat else tuple(c for c in CANDIDATE_CHECKS if c != "wat")
                row["cases"] += 1
                if UNSUPPORTED in res:
                    row["unsupported"] += 1
                    profile[tag] = "unsupported: " + res[UNSUPPORTED]
                    listed = [k for k in xfail if k[0] == tag]
                    used.update(listed)
                    problems += [f"XFAIL-UNSUPPORTED {k[0]} {k[1]}: listed, but the candidate declines the case" for k in listed]
                    continue
                row["tested"] += 1
                if "obs:" + DATACOUNT_OBS in res:
                    observed.append((tag, res["obs:" + DATACOUNT_OBS]))
                before = dict(counts)
                tally(tag, res, checks, xfail, used, counts, problems)
                cls = case_class(before, counts)
                if cls == "partly-unchecked":
                    row["unchecked"] += 1
                elif cls == "agree":
                    row["agree"] += 1
                profile[tag] = {c: ("pass" if res[c] is None else "n/a" if res[c] == NA else "fail: " + res[c])
                                for c in checks if c in res}
            fam_rows.append((d.name, row))
    stale = set(xfail) - used
    for k in sorted(stale):
        problems.append(f"STALE xfail entry {k[0]} {k[1]}: no such case in the selected families")
    for p in problems:
        print(p)
    if unsupported is not None:
        # The overlap the candidate is actually tested on, apart from what it declines.
        print("family              cases  unsupported  tested  agree-on-all-checks  partly-unchecked")
        for name, r in fam_rows:
            print(f"{name:<20}{r['cases']:>5}{r['unsupported']:>13}{r['tested']:>8}{r['agree']:>21}{r['unchecked']:>18}")
        tot = {k: sum(r[k] for _, r in fam_rows) for k in ("cases", "unsupported", "tested", "agree", "unchecked")}
        print(f"{'total':<20}{tot['cases']:>5}{tot['unsupported']:>13}{tot['tested']:>8}{tot['agree']:>21}{tot['unchecked']:>18}")
        counts["unsupported-cases"] = tot["unsupported"]
    if observed:
        # Separate from every check above: the exact `wat` results and their counts stand as they are.
        for tag, outcome in observed:
            print(f"observation {DATACOUNT_OBS} {tag}: {outcome}")
        held = sum(o == "holds" for _, o in observed)
        print(f"observation {DATACOUNT_OBS}: holds on {held} of {len(observed)} cases whose `wat` check "
              "failed; this is not a `wat` pass and changes no count")
    if args.profile_out:
        pathlib.Path(args.profile_out).write_text(json.dumps(profile, indent=1, sort_keys=True) + "\n")
    print(" ".join(f"{k}={v}" for k, v in counts.items()))
    return 1 if problems else 0


# ---------------------------------------------------------------------------------------------
# Self test: the comparisons must notice wrong records and wrong expectations.


def cmd_selftest(args):
    fams = load_families()
    checked = 0
    for d, meta in fams:
        rec = json.loads((d / "baseline.json").read_text())
        for case in meta["case"]:
            obs = rec[case["file"]]
            if expectation_problems(case, obs):
                print(f"FAIL selftest: committed record of {d.name}/{case['file']} breaks its expectation")
                return 1
            flipped = dict(case, expect="reject" if case["expect"] == "accept" else "accept")
            if case["expect"] != "accept":
                flipped.pop("error")
            else:
                flipped["error"] = "x"
                for k in CHECK_FIELDS:
                    flipped.pop(k, None)
            if not expectation_problems(flipped, obs):
                print(f"FAIL selftest: flipped expectation of {d.name}/{case['file']} not detected")
                return 1
            mutated = copy.deepcopy(obs)
            key = "core_sha256" if "core_sha256" in mutated else "diagnostic"
            mutated[key] = "0" + str(mutated[key])
            if not compare_records(obs, mutated):
                print(f"FAIL selftest: altered {key} of {d.name}/{case['file']} not detected")
                return 1
            if case["expect"] == "accept":
                for k in CHECK_FIELDS:
                    if obs[k].startswith(BLOCKED):
                        continue
                    alt = dict(obs, **{k: "differs" if obs[k] == "ok" else "ok"})
                    if not expectation_problems(case, alt):
                        print(f"FAIL selftest: altered {k} of {d.name}/{case['file']} not detected")
                        return 1
            checked += 1
    # A section split must round-trip the sections it keeps.
    sample = b"\x00asm\x01\x00\x00\x00" + b"\x00\x05\x04name" + b"\x01\x04\x01\x60\x00\x00"
    core, custom = split_custom(sample)
    assert core == b"\x00asm\x01\x00\x00\x00\x01\x04\x01\x60\x00\x00" and custom[0][0] == "name"
    # Per-case classification: tally, then case_class, on synthetic candidate results.
    def classify(res, xf):
        counts = {"pass": 0, "xfail": 0, "fail": 0, "xpass": 0, "unchecked": 0}
        with contextlib.redirect_stdout(io.StringIO()):
            tally("f/c.wax", res, CANDIDATE_CHECKS, xf, set(), counts, [])
        return case_class(dict.fromkeys(counts, 0), counts), counts
    ok = dict.fromkeys(CANDIDATE_CHECKS)
    wat_listed = {("f/c.wax", "wat"): "limit"}
    for name, res, xf, want_cls, want in [
        ("all pass", ok, {}, "agree", {"pass": 5}),
        ("expected failure", dict(ok, wat="differs"), wat_listed, "disagree", {"pass": 4, "xfail": 1}),
        ("XPASS", ok, wat_listed, "disagree", {"pass": 4, "xpass": 1}),
        ("failure", dict(ok, core="differs"), {}, "disagree", {"pass": 4, "fail": 1}),
        ("unchecked", dict(ok, core=NA, metadata=NA, wat=NA), {}, "partly-unchecked", {"pass": 2, "unchecked": 3}),
        ("unchecked and failure", dict(ok, core=NA, validate="invalid"), {}, "partly-unchecked",
         {"pass": 3, "fail": 1, "unchecked": 1}),
        ("unchecked and expected failure", dict(ok, core=NA, wat="differs"), wat_listed, "partly-unchecked",
         {"pass": 3, "xfail": 1, "unchecked": 1}),
        ("not reached", {"accept": "differs"}, {}, "disagree", {"fail": 1}),
    ]:
        cls, counts = classify(res, xf)
        got = {k: v for k, v in counts.items() if v}
        if (cls, got) != (want_cls, want):
            print(f"FAIL selftest: classification of '{name}': {cls} {got}, expected {want_cls} {want}")
            return 1
    n_obs = selftest_datacount()
    if n_obs is None:
        return 1
    msg = f"selftest ok: {checked} cases, 8 classification cases, {n_obs} DataCount controls"
    if args.with_wasm_tools:
        n_wt = selftest_datacount_wasm_tools()
        if n_wt is None:
            return 1
        msg += f", {n_wt} DataCount controls with the pinned wasm-tools"
    print(msg)
    return 0


def dc_sec(sid, payload, size=None):
    """A section; its size is `payload`'s length unless `size` (raw LEB128 bytes) is given."""
    return bytes([sid]) + (size if size is not None else bytes([len(payload)])) + payload


def dc_module(code=b"", datacount=(1,), types=b"\x01\x60\x00\x00", type_size=None):
    """A () -> () function with body `code`, one memory, one passive data segment "a", and one
    DataCount section per entry of `datacount` (a count, or a raw payload as bytes). Written byte
    by byte; every payload here is under 128 bytes."""
    body = b"\x00" + code + b"\x0b"
    dcs = b"".join(dc_sec(12, d if isinstance(d, bytes) else bytes([d])) for d in datacount)
    return (b"\x00asm\x01\x00\x00\x00" + dc_sec(1, types, type_size) + dc_sec(3, b"\x01\x00")
            + dc_sec(5, b"\x01\x00\x01") + dcs + dc_sec(10, b"\x01" + bytes([len(body)]) + body)
            + dc_sec(11, b"\x01\x01\x01a"))


def selftest_datacount():
    """Positive and negative controls for `datacount_observation`, without any tool: the
    validator is a stub, so these test the structural conditions only. The number of controls, or
    None after printing the first failure."""
    yes, no = (lambda b: True), (lambda b: False)
    plain, stripped = dc_module(), dc_module(datacount=())
    drop = b"\xfc\x09\x00"
    controls = [
        # (name, candidate, reassembled, validator, expected outcome prefix)
        ("positive: only an unneeded DataCount differs", plain, stripped, yes, "holds"),
        ("positive: a type section size padded to 5 bytes (a valid u32)",
         dc_module(type_size=b"\x84\x80\x80\x80\x00"), dc_module(datacount=(), type_size=b"\x84\x80\x80\x80\x00"),
         yes, "holds"),
        ("candidate section size in 6 bytes (overlong u32)", dc_module(type_size=b"\x84\x80\x80\x80\x80\x00"),
         stripped, yes, "no: malformed section framing in the candidate"),
        ("reassembled section size in 6 bytes (overlong u32)", plain,
         dc_module(datacount=(), type_size=b"\x84\x80\x80\x80\x80\x00"), yes,
         "no: malformed section framing in the reassembled module"),
        ("candidate section size past the end", dc_module(type_size=b"\x7f"), stripped, yes,
         "no: malformed section framing in the candidate"),
        ("truncated candidate", plain[:-1], stripped, yes, "no: malformed section framing in the candidate"),
        ("bad magic", b"\x00asn" + plain[4:], stripped, yes, "no: malformed section framing in the candidate"),
        ("data.drop", dc_module(drop), dc_module(drop, datacount=()), yes, "no: a code section may use"),
        ("data.drop, sub-opcode in 3 bytes", dc_module(b"\xfc\x89\x80\x00\x00"),
         dc_module(b"\xfc\x89\x80\x00\x00", datacount=()), yes, "no: a code section may use"),
        ("memory.init", dc_module(b"\x41\x00\x41\x00\x41\x00\xfc\x08\x00\x00"),
         dc_module(b"\x41\x00\x41\x00\x41\x00\xfc\x08\x00\x00", datacount=()), yes, "no: a code section may use"),
        ("two DataCount sections", dc_module(datacount=(1, 1)), stripped, yes, "no: 2 DataCount"),
        ("DataCount payload with a trailing byte", dc_module(datacount=(b"\x01\x00",)), stripped, yes,
         "no: malformed DataCount payload"),
        ("DataCount payload overlong", dc_module(datacount=(b"\x81\x80\x80\x80\x80\x00",)), stripped, yes,
         "no: malformed DataCount payload"),
        ("DataCount not equal to the data count", dc_module(datacount=(2,)), stripped, yes, "no: DataCount differs"),
        ("another section differs", plain, dc_module(datacount=(), types=b"\x01\x60\x00\x01\x7f"), yes,
         "no: other sections differ"),
        ("reassembled module keeps a DataCount", plain, plain, yes, "no: the reassembled module has"),
        ("candidate without a DataCount", stripped, stripped, yes, "no: 0 DataCount"),
        ("validator refuses the stripped module", plain, stripped, no,
         "no: the module without its DataCount section does not validate"),
    ]
    for name, cand, back, val, want in controls:
        got = datacount_observation(cand, back, val)
        if not got.startswith(want):
            print(f"FAIL selftest: DataCount control '{name}': {got!r}, expected {want!r}")
            return None
    return len(controls)


def selftest_datacount_wasm_tools():
    """The controls that need the pinned wasm-tools (`selftest --with-wasm-tools`; required there,
    never skipped): the validator side condition is real. The number of controls, or None after
    printing the first failure."""
    _, wt_sha, wt = wasm_tools_pin()
    wt = require_tool(wt, wt_sha, "tools/wasm-tools/tests/fetch-pins.sh wasm-tools")

    def validates(b):
        with tempfile.TemporaryDirectory() as t:
            f = pathlib.Path(t) / "m.wasm"
            f.write_bytes(b)
            return wt_validate(wt, f, None) == "ok"

    drop = b"\xfc\x09\x00"
    controls = [
        ("the positive control holds with the real validator",
         datacount_observation(dc_module(), dc_module(datacount=()), validates) == "holds"),
        ("the positive module validates with its DataCount", validates(dc_module())),
        ("data.drop validates with its DataCount", validates(dc_module(drop))),
        ("data.drop without DataCount is refused", not validates(dc_module(drop, datacount=()))),
        ("memory.init without DataCount is refused",
         not validates(dc_module(b"\x41\x00\x41\x00\x41\x00\xfc\x08\x00\x00", datacount=()))),
    ]
    for name, ok in controls:
        if not ok:
            print(f"FAIL selftest: DataCount control with wasm-tools: {name}")
            return None
    return len(controls)


DOC = REPO / "docs/projects/wasm-wax-conformance.md"
BEGIN, END = "<!-- BEGIN harness.py report -->", "<!-- END harness.py report -->"


def report_text():
    """The coverage tables of the doc, generated from family.toml and baseline.json."""
    rows = ["| family | title | accept | reject | crash | covers tags |", "|---|---|---|---|---|---|"]
    limits = ["| case | check | reason |", "|---|---|---|"]
    tot = {"accept": 0, "reject": 0, "crash": 0}
    for d, meta in load_families():
        n = {"accept": 0, "reject": 0, "crash": 0}
        tags = set()
        for c in meta["case"]:
            n[c["expect"]] += 1
            tags |= set(c["covers"])
            for k in CHECK_FIELDS:
                if c.get(k, "ok") != "ok":
                    limits.append(f"| `{d.name}/{c['file']}` | {k} | {c[k][len('limit: '):]} |")
            if c["expect"] == "crash":
                limits.append(f"| `{d.name}/{c['file']}` | crash | intended {c['intended']}: {c['note']} |")
        for k in tot:
            tot[k] += n[k]
        rows.append(f"| {d.name} | {meta['title']} | {n['accept']} | {n['reject']} | {n['crash']} | {len(tags)} |")
    rows.append(f"| **total** | | **{tot['accept']}** | **{tot['reject']}** | **{tot['crash']}** | |")
    return "\n".join([BEGIN, "", *rows, "", "Declared limits and recorded reference crashes:", "", *limits, "", END])


def cmd_report(args):
    text = report_text()
    if not args.check:
        print(text)
        return 0
    doc = DOC.read_text()
    i, j = doc.find(BEGIN), doc.find(END)
    if i < 0 or j < 0:
        raise LintError(f"{DOC}: no generated report block")
    if doc[i : j + len(END)] != text:
        print(f"FAIL: the report in {DOC.relative_to(REPO)} is stale (harness.py report --write)")
        return 1
    print("report ok")
    return 0


def cmd_report_write(_args):
    doc = DOC.read_text()
    i, j = doc.find(BEGIN), doc.find(END)
    DOC.write_text(doc[:i] + report_text() + doc[j + len(END) :])
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("fetch")
    sub.add_parser("lint")
    st = sub.add_parser("selftest")
    st.add_argument("--with-wasm-tools", action="store_true",
                    help="also run the DataCount controls that need the pinned wasm-tools validator")
    rp = sub.add_parser("report")
    rp.add_argument("--check", action="store_true", help="fail when the doc's generated block is stale")
    rp.add_argument("--write", action="store_true", help="rewrite the doc's generated block")
    b = sub.add_parser("baseline")
    b.add_argument("--update", action="store_true")
    b.add_argument("--family", action="append")
    c = sub.add_parser("candidate")
    c.add_argument("--compiler", required=True)
    c.add_argument("--xfail")
    c.add_argument("--wat", action="store_true", help="also check the candidate's -f wat output")
    c.add_argument("--wat-arg", action="append", help="extra option for the -f wat run (repeatable), e.g. --wat-arg=--desugar")
    c.add_argument("--strict-metadata", action="store_true", help="compare hint section contents")
    c.add_argument("--family", action="append")
    c.add_argument("--unsupported", metavar="REGEX",
                   help="a candidate that exits non-zero with a stderr line matching REGEX declines the case "
                        "as outside its profile: counted as unsupported, never as a pass or an agreeing rejection")
    c.add_argument("--profile-out", metavar="FILE", help="write each case's outcome (unsupported or per check) as JSON")
    c.add_argument("--observe-datacount", action="store_true",
                   help=f"with --wat, also print the separate {DATACOUNT_OBS} observation for each case whose "
                        "WAT reassembles to other sections; it is not a check and changes no count, profile "
                        "or exit status")
    args = ap.parse_args()
    try:
        if args.cmd == "report" and args.write:
            return cmd_report_write(args)
        return {"report": cmd_report, "fetch": cmd_fetch, "lint": cmd_lint, "selftest": cmd_selftest,
                "baseline": cmd_baseline, "candidate": cmd_candidate}[args.cmd](args)
    except (ToolError, LintError) as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
