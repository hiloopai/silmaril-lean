#!/usr/bin/env python3
"""Differentially check Lean Wax against upstream's wasmoo runtime corpus.

The corpus is fetched into the local tool cache from the pinned upstream commit.
It is deliberately not stored in this repository because upstream marks it
LGPL-2.1 with the wasmoo linking exception.

Usage:
  python3 -I tests/wax-full/wasmoo-differential.py fetch
  python3 -I tests/wax-full/wasmoo-differential.py run --compiler PATH
"""

import argparse
import hashlib
import os
import pathlib
import subprocess
import sys
import tarfile
import tempfile
import urllib.request


SIL_TOOLS = pathlib.Path(os.environ.get("SIL_TOOLS", pathlib.Path.home() / ".cache/silmaril-tools"))
WAX_VERSION = "0.3.0"
WAX_COMMIT = "a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047"
WAX_SOURCE_URL = f"https://codeload.github.com/ocsigen/wax/tar.gz/{WAX_COMMIT}"
WAX_SOURCE_SHA256 = "b0bef84cf254480652ae666f02f7b66c46d177d6091a83ed80e0d9b4ecfd3b06"
WASMOO_DIR = SIL_TOOLS / f"wax-{WAX_VERSION}-wasmoo-{WAX_COMMIT[:8]}"
WAX_SOURCE_ARCHIVE = SIL_TOOLS / f"wax-{WAX_COMMIT[:8]}.tar.gz"
WAX_SOURCE_MARKER = WASMOO_DIR / ".source-sha256"

EXPECTED_CASES = tuple(sorted("""
array backtrace bigarray bigstring blake2 compare custom domain dynlink effect-native
effect fail float float32 fs gc graphics hash int32 int64 ints io jslib
jslib_js_of_ocaml jsstring lexing marshal md5 nat obj parsing printexc prng promise
runtime_events stdlib str string sync sys toplevel unix wasi_errors wasi_memory weak zstd
""".split()))

COMMON_DEFINES = (
    "-D", "ocaml_version=5.2.0",
    "-D", "effects=cps",
    "-D", "cps=false",
    "-D", "jspi=false",
    "-D", "native=true",
    "-D", "oxcaml=false",
)

# These are the only expected Lean-versus-reference verdict differences on the
# baseline compiler. Every listed entry must still differ, and every unlisted
# difference fails the run. The mode-specific entries record the actual result
# of the pinned baseline. `jslib` is accepted in the wasi=true configuration.
EXPECTED_DIFFERENCES = {
    "array": ("statement dispatch/match", "false", "true"),
    "bigarray": ("statement dispatch/match", "true"),
    "bigstring": ("statement dispatch/match", "false", "true"),
    "compare": ("statement dispatch/match", "false", "true"),
    "effect": ("statement dispatch/match", "false", "true"),
    "hash": ("statement dispatch/match", "false", "true"),
    "io": ("while body-local scope in the step", "false", "true"),
    "jslib": ("statement dispatch/match", "false"),
    "obj": ("statement dispatch/match", "false", "true"),
    "unix": ("while body-local scope in the step", "false", "true"),
}

# wasm-tools 1.262.0 cannot read these valid reference WAT outputs. The
# corresponding binary is still validated, and every unlisted WAT parse failure
# remains a hard error. A listed case that starts parsing is stale and fails.
WAT_PARSE_SKIPS = {
    "false": {
        "domain", "effect-native", "effect", "fs", "io", "stdlib", "sys", "unix",
        "wasi_errors", "wasi_memory",
    },
    "true": {
        "domain", "effect-native", "effect", "graphics", "jslib_js_of_ocaml", "jsstring",
        "promise", "stdlib", "toplevel",
    },
}


class Failure(Exception):
    pass


def sha256(path):
    digest = hashlib.sha256()
    with pathlib.Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def require_executable(path, label):
    if not path.is_file() or not os.access(path, os.X_OK):
        raise Failure(f"missing {label}: {path}")
    return str(path)


def verify_cases(directory):
    directory = pathlib.Path(directory)
    if not directory.is_dir():
        raise Failure(f"missing wasmoo directory: {directory}; run fetch")
    got = tuple(sorted(p.stem for p in directory.glob("*.wax")))
    if got != EXPECTED_CASES:
        missing = sorted(set(EXPECTED_CASES) - set(got))
        extra = sorted(set(got) - set(EXPECTED_CASES))
        raise Failure(f"wasmoo case set changed, missing={missing}, extra={extra}")
    return [directory / f"{name}.wax" for name in EXPECTED_CASES]


def fetch_source():
    SIL_TOOLS.mkdir(parents=True, exist_ok=True)
    if WASMOO_DIR.exists():
        if not WAX_SOURCE_MARKER.is_file() or WAX_SOURCE_MARKER.read_text().strip() != WAX_SOURCE_SHA256:
            raise Failure(f"unverified source cache {WASMOO_DIR}, remove it and run fetch again")
        verify_cases(WASMOO_DIR)
        print(f"ok {WASMOO_DIR} ({len(EXPECTED_CASES)} cases)")
        return
    with tempfile.TemporaryDirectory(prefix="wax-wasmoo-") as temp:
        archive = WAX_SOURCE_ARCHIVE
        if archive.is_file():
            got = sha256(archive)
        else:
            download = pathlib.Path(temp) / "wax.tar.gz"
            print(f"downloading {WAX_SOURCE_URL}")
            with urllib.request.urlopen(WAX_SOURCE_URL) as response, download.open("wb") as stream:
                while chunk := response.read(1024 * 1024):
                    stream.write(chunk)
            got = sha256(download)
            if got == WAX_SOURCE_SHA256:
                download.replace(archive)
        if got != WAX_SOURCE_SHA256:
            raise Failure(f"upstream archive SHA-256 {got}, want {WAX_SOURCE_SHA256}")
        with tarfile.open(archive, "r:gz") as source:
            members = [m for m in source.getmembers() if m.name.endswith("/test/wasmoo/wax") or "/test/wasmoo/wax/" in m.name]
            if not members:
                raise Failure("upstream archive has no test/wasmoo/wax directory")
            staging = pathlib.Path(temp) / "wasmoo"
            staging.mkdir()
            prefix = next(m.name for m in members if m.name.endswith("/test/wasmoo/wax")) + "/"
            for member in source.getmembers():
                if not member.name.startswith(prefix) or not member.name.endswith(".wax"):
                    continue
                relative = pathlib.PurePosixPath(member.name[len(prefix):])
                if len(relative.parts) != 1:
                    raise Failure(f"unexpected nested wasmoo path {member.name}")
                target = staging / relative.name
                with source.extractfile(member) as input_stream, target.open("wb") as output_stream:
                    output_stream.write(input_stream.read())
        verify_cases(staging)
        staging.rename(WASMOO_DIR)
        WAX_SOURCE_MARKER.write_text(WAX_SOURCE_SHA256 + "\n")
    print(f"installed {WASMOO_DIR} ({len(EXPECTED_CASES)} cases)")


def run_command(argv, timeout=180):
    try:
        return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise Failure(f"timeout running {' '.join(map(str, argv))}") from error


def first_line(data):
    lines = data.decode("utf-8", "replace").splitlines()
    return lines[0] if lines else ""


def leb(data, position):
    value, shift = 0, 0
    while True:
        byte = data[position]
        position += 1
        value |= (byte & 0x7F) << shift
        if byte < 0x80:
            return value, position
        shift += 7


def core_sections(data):
    if data[:8] != b"\x00asm\x01\x00\x00\x00":
        raise Failure("output is not a WebAssembly core module")
    sections = []
    position = 8
    while position < len(data):
        start = position
        section_id = data[position]
        size, body = leb(data, position + 1)
        end = body + size
        if end > len(data):
            raise Failure("WebAssembly section extends past output")
        if section_id != 0:
            sections.append(data[start:end])
        position = end
    return data[:8] + b"".join(sections)


def compile_one(compiler, source, output, mode, fmt=None, reference=False):
    command = [compiler, str(source), "-o", str(output)]
    if reference:
        command += ["--color=never"]
    if reference:
        command += ["--error-format=short"]
    command += ["-D", f"wasi={mode}", *COMMON_DEFINES]
    if fmt:
        command += ["-f", fmt, "--desugar"]
    result = run_command(command)
    return result


def validate(wasm_tools, path):
    result = run_command([wasm_tools, "validate", "--features", "all", str(path)])
    return result.returncode == 0, first_line(result.stderr)


def assemble_wat(wasm_tools, wat, output):
    result = run_command([wasm_tools, "parse", str(wat), "-o", str(output)])
    return result.returncode == 0, first_line(result.stderr)


def check_case(reference, candidate, wasm_tools, source, mode, work):
    name = source.stem
    ref_wasm = work / f"{name}.reference.wasm"
    cand_wasm = work / f"{name}.candidate.wasm"
    ref = compile_one(reference, source, ref_wasm, mode, reference=True)
    cand = compile_one(candidate, source, cand_wasm, mode)
    if ref.returncode != 0:
        raise Failure(f"{name} wasi={mode}: reference rejected ({ref.returncode}): {first_line(ref.stderr)}")
    ok, detail = validate(wasm_tools, ref_wasm)
    if not ok:
        raise Failure(f"{name} wasi={mode}: wasm-tools rejected reference binary: {detail}")
    expected = name in EXPECTED_DIFFERENCES and mode in EXPECTED_DIFFERENCES[name][1:]
    if cand.returncode != 0:
        if not expected:
            raise Failure(f"{name} wasi={mode}: unexpected candidate rejection ({cand.returncode}): {first_line(cand.stderr)}")
        return "expected-difference"
    if expected:
        raise Failure(f"{name} wasi={mode}: expected difference is stale, candidate accepted")
    reference_data = ref_wasm.read_bytes()
    candidate_data = cand_wasm.read_bytes()
    if core_sections(reference_data) != core_sections(candidate_data):
        raise Failure(f"{name} wasi={mode}: non-custom sections differ")
    reference_wat_skipped = False
    for label, wasm in (("reference", ref_wasm), ("candidate", cand_wasm)):
        ok, detail = validate(wasm_tools, wasm)
        if not ok:
            raise Failure(f"{name} wasi={mode}: wasm-tools rejected {label} binary: {detail}")
        wat = work / f"{name}.{label}.wat"
        compiled = compile_one(reference if label == "reference" else candidate, source, wat, mode, fmt="wat", reference=label == "reference")
        if compiled.returncode != 0:
            raise Failure(f"{name} wasi={mode}: {label} WAT failed: {first_line(compiled.stderr)}")
        roundtrip = work / f"{name}.{label}.roundtrip.wasm"
        ok, detail = assemble_wat(wasm_tools, wat, roundtrip)
        if not ok:
            if label == "reference" and name in WAT_PARSE_SKIPS[mode]:
                reference_wat_skipped = True
                continue
            if label == "candidate" and reference_wat_skipped:
                continue
            raise Failure(f"{name} wasi={mode}: {label} WAT failed to reassemble: {detail}")
        ok, detail = validate(wasm_tools, roundtrip)
        if not ok:
            raise Failure(f"{name} wasi={mode}: wasm-tools rejected {label} WAT reassembly: {detail}")
    if name in WAT_PARSE_SKIPS[mode] and not reference_wat_skipped:
        raise Failure(f"{name} wasi={mode}: WAT skip is stale, reference WAT now reassembles")
    return "wat-skip" if reference_wat_skipped else "ok"


def run_suite(args):
    cases = verify_cases(args.source_dir or WASMOO_DIR)
    reference = require_executable(pathlib.Path(args.reference), "reference compiler")
    candidate = require_executable(pathlib.Path(args.compiler), "candidate compiler")
    wasm_tools = require_executable(pathlib.Path(args.wasm_tools), "wasm-tools")
    total = 0
    expected = 0
    with tempfile.TemporaryDirectory(prefix="wax-wasmoo-run-") as temp:
        work = pathlib.Path(temp)
        for mode in ("false", "true"):
            mode_ok = 0
            mode_expected = 0
            mode_skipped = 0
            for source in cases:
                outcome = check_case(reference, candidate, wasm_tools, source, mode, work)
                total += 1
                if outcome == "ok":
                    mode_ok += 1
                elif outcome == "wat-skip":
                    mode_skipped += 1
                else:
                    mode_expected += 1
                    expected += 1
            print(f"wasi={mode}: {mode_ok} matched, {mode_expected} expected differences, {mode_skipped} WAT skips, {len(cases)} total")
    print(f"pass: {total} observations, {expected} expected differences")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("fetch")
    run = commands.add_parser("run")
    run.add_argument("--compiler", required=True, help="candidate compiler executable")
    run.add_argument("--reference", default=str(SIL_TOOLS / "wax-0.3.0/wax"))
    run.add_argument("--wasm-tools", default=str(SIL_TOOLS / "wasm-tools-1.262.0/wasm-tools"))
    run.add_argument("--source-dir", type=pathlib.Path)
    args = parser.parse_args()
    try:
        if args.command == "fetch":
            fetch_source()
        else:
            run_suite(args)
    except Failure as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
