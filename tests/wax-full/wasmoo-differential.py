#!/usr/bin/env python3
"""Differentially check compilers against upstream's wasmoo runtime corpus.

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
import shutil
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

EXPECTED_CASE_DIGESTS = dict(line.split() for line in """
array ec2412a5ac918e18f7be982954219c599fcc0f03928fc30d721c437bfb5c73d7
backtrace bb7b2ad0ebbc7b11e73186313949b0066bac192ddeb80c9a2756653578e6e08a
bigarray e9dfb7e628885dea4dda6e768467323aced52c2065bc0ed0fa749a7b5cbb9bd7
bigstring 1c263c2efe211bb8e00bb7091944a2e4980ddaeb6a91baff03e934abf4495411
blake2 2303c4ec0ec5095872fc4084e8018a98ef8bfbfc5bcf6a764e391c909af30c7f
compare b8ef0343fab00f6ef094cebb1553a40941513804deb9016677d208a0ec16e1a5
custom b22f6e77f943c167a286159d5b282ae331e39544536ff727829abf6fc1eecfa3
domain 47c6f1d60cbc7e2bbb9827525bd354cb5841a09664f95fbeb720f19415f1fc62
dynlink c6b13f45d82f3b2aa73bb09ac318c14c456d8aa9bc65d430be4128335e014483
effect-native 17522bc72560c645cab3e5b7d821c1dfc331030514b7d17982caf1289cd70408
effect e96a2688dc1f6e8da44ad7821df12808b1b7ce745177521a08b00fa544ff9aa1
fail 7e95ad038b14b8709fca85ffebf68aa63fe38d50c72e095b0e44e34174128b9a
float 121f9a84843f2bc9c1440e059ac0d2e25d28b10336064fc03b56a91ea52a8c11
float32 2d375cdfd495174939b655e50f0ecfa80e22dcc77098bd5ec49ac5a99f30590d
fs 3be4fe9ece2c07717c53837202854af869190481e6b53b51e08e074876b9bb34
gc d1f956e7a42403560dc17c0456c1fcccfdb1e33e2b2f5ad81d402c46f8823707
graphics 281915435d719afd54e42941e039c0dbd04515a0f6a3c1f182129d7a360bfcfa
hash 69d2afa61cda00e1fc4c4e500071fc5b98233f23517b4ab38a4b5953e0a4af7c
int32 d76d17dc937b91db98f5db108c5b1add5f81c8c38ff33ba8d889ddbe4d6a8d4d
int64 b8c01d20650a04a212ddf7e363d192f0ae1d5f79afad0ebf9db7ee6ad3ec02f9
ints 4ef59c1d27e5763c1b7cd52f7347bd2f0fed6c8c9a7704ac319421ce1c11a848
io ad0dd7705cbdcb65e00871c96fb6a28102a9b821de606ef2222d48fe487e0194
jslib dfa55c6d3437da2a7070be980e05757d1e748df0eff6c1df69c8b231533c225b
jslib_js_of_ocaml 47e95ca06be957d39c4eff35d69819d2320fae1e99d79ad150c66df55ee29002
jsstring fc670e8558970b78276c9b5dc9cf0f8cb0365d03c7f8908586ed9f6b99a31590
lexing 46d567450aaf416e806055b808cf32f77528dce6cba2b9040c1d62fe69556701
marshal 0ab16fe73b7220694e65dfd60228fa0c27976a4b76568b9adf30d61f4bc2e90f
md5 13ab2f9a0d3d56628dd78dfe3af5b14c31bdd691df932ed9b77b39f9da26cca2
nat d1290975f2937819448f20f3b8ce83a771cb36dbc8fe8febab3616a02aec419c
obj 632fac7d5132a72befcdf2a4acf59a91d57f0ded0d3f646d56e24fcb856d4eca
parsing ab208e38d5102dd3a4cc799461905f8c6f9e0a7cd76a908df7a30c1c49aa5272
printexc 504181711a4ea20acccb4ac3d10b02db01ce6030650733abca8857ddf5b7bc09
prng 71256b6dd53fdc378cce533ab32798346270ae1fae6b86cbe1aada6b116711e4
promise 4bd82d178ce0764c7d3b2a6e0b59feef0940769478a8424b4f3bbac9633dacd3
runtime_events 71b4c5759a2516085b733065ad701a4ae83f768ee5c513ca6b9883e90342298e
stdlib 5d7b9b93f15476870c4c9e5460dff04bff95a0cb2897fd05a48c8587cd5c24f5
str b379bd6cb4cad3bf6ff68070afa56b84e8672dde7be01ea94747e07af11ccfce
string bf8c17cb1586178fb60dc452b7adb14403dc89c35099ec499b558444e998ff0e
sync cf32089873248af073b42e615731e89a04dc615ac0f8b1de63d238e3fc1e4c1e
sys f487cf88f7cca0db2b80e965cac7c1e4c510f613633018de470152c9a550620e
toplevel 3e4e5ba05d390479614f9679b40a38963de381b42edbd40b37ad5a5664db7485
unix b493d8a7cdaef7f00930163a3ec32ccacd4b8423ab203b1e866908ce53a53f50
wasi_errors 6114b2610f83b9761885369f78af69e54a5b5b784446706b5ab9aaa577ac1398
wasi_memory 51cc8d93f5c144b07505d2034bd28ce0adc2c1a1fc7d264e6917024e30fd91d0
weak 0fd3b164e35808c8dabe985819d1cfef8ad83937a87c8c0c005eda916dc8419d
zstd 04590d6cfb49634dedc5fd559efb7f9d66f81bab4131bec66744a6cee44cd67c
""".splitlines() if line.strip())

COMMON_DEFINES = (
    "-D", "ocaml_version=5.2.0",
    "-D", "effects=cps",
    "-D", "cps=false",
    "-D", "jspi=false",
    "-D", "native=true",
    "-D", "oxcaml=false",
)

# Current main has no expected verdict differences in this corpus. New
# rejections fail immediately, and any later expected entry must include an
# exact mode-specific diagnostic.
EXPECTED_DIFFERENCES = {}

# wasm-tools 1.262.0 cannot read these valid reference WAT outputs. The
# corresponding binary is still validated, and every unlisted WAT parse failure
# remains a hard error. A listed case that starts parsing is stale and fails.
WAT_PARSE_SKIPS = {
    "false": {
        "reference": {
            **dict.fromkeys(("domain", "effect", "fs", "io", "stdlib", "sys", "unix"), "error: unknown operator or unexpected token"),
            **dict.fromkeys(("effect-native", "wasi_errors", "wasi_memory"), "error: expected at least one module field"),
        },
        "candidate": dict.fromkeys(("effect-native", "wasi_errors", "wasi_memory"), "error: expected at least one module field"),
    },
    "true": {
        "reference": {
            **dict.fromkeys(("domain", "effect"), "error: unknown operator or unexpected token"),
            **dict.fromkeys(("effect-native", "graphics", "jslib_js_of_ocaml", "jsstring", "promise", "toplevel"), "error: expected at least one module field"),
            "stdlib": "error: unknown operator or unexpected token",
        },
        "candidate": dict.fromkeys(("effect-native", "graphics", "jslib_js_of_ocaml", "jsstring", "promise", "toplevel"), "error: expected at least one module field"),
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
    if set(EXPECTED_CASE_DIGESTS) != set(EXPECTED_CASES):
        raise Failure("internal case digest manifest does not match the expected case set")
    cases = [directory / f"{name}.wax" for name in EXPECTED_CASES]
    mismatched = [f"{path.name}: {sha256(path)}" for path in cases if sha256(path) != EXPECTED_CASE_DIGESTS[path.stem]]
    if mismatched:
        raise Failure(f"wasmoo source digest mismatch ({', '.join(mismatched)})")
    return cases


def verify_default_cache():
    if not WAX_SOURCE_MARKER.is_file() or WAX_SOURCE_MARKER.read_text().strip() != WAX_SOURCE_SHA256:
        raise Failure(f"unverified source cache {WASMOO_DIR}, run fetch again")
    if not WAX_SOURCE_ARCHIVE.is_file() or sha256(WAX_SOURCE_ARCHIVE) != WAX_SOURCE_SHA256:
        raise Failure(f"unverified source archive {WAX_SOURCE_ARCHIVE}, run fetch again")
    return verify_cases(WASMOO_DIR)


def fetch_source():
    SIL_TOOLS.mkdir(parents=True, exist_ok=True)
    if WASMOO_DIR.exists():
        verify_default_cache()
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
    pathlib.Path(output).unlink(missing_ok=True)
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
    return result.returncode == 0, first_line(result.stderr), result.returncode


def require_wat_skip(name, mode, label, returncode, detail):
    expected = WAT_PARSE_SKIPS[mode][label].get(name)
    if returncode == 0:
        if expected is not None:
            raise Failure(f"{name} wasi={mode}: {label} WAT skip is stale")
        return False
    if expected is None:
        raise Failure(f"{name} wasi={mode}: {label} WAT failed to reassemble: {detail}")
    if returncode < 0:
        raise Failure(f"{name} wasi={mode}: {label} WAT parser terminated by signal {-returncode}")
    if detail != expected:
        raise Failure(f"{name} wasi={mode}: {label} WAT parser diagnostic {detail!r}, want {expected!r}")
    return True


def require_expected_rejection(name, mode, candidate_result):
    expected = EXPECTED_DIFFERENCES.get(name)
    if expected is None or mode not in expected["diagnostic"]:
        if candidate_result.returncode < 0:
            detail = f"signal {-candidate_result.returncode}"
        else:
            detail = f"exit {candidate_result.returncode}: {first_line(candidate_result.stderr)}"
        raise Failure(f"{name} wasi={mode}: unexpected candidate rejection ({detail})")
    if candidate_result.returncode != 1:
        raise Failure(f"{name} wasi={mode}: expected a diagnostic rejection, got signal/crash ({candidate_result.returncode})")
    if candidate_result.stdout:
        raise Failure(f"{name} wasi={mode}: expected rejection wrote to stdout")
    want = expected["diagnostic"][mode]
    got = candidate_result.stderr.decode("utf-8", "replace").strip()
    if got != want:
        raise Failure(f"{name} wasi={mode}: expected diagnostic {want!r}, got {got!r}")


def check_case(reference, candidate, wasm_tools, source, mode, work):
    name = source.stem
    work = work / name
    work.mkdir()
    ref_wasm = work / f"{name}.reference.wasm"
    cand_wasm = work / f"{name}.candidate.wasm"
    ref = compile_one(reference, source, ref_wasm, mode, reference=True)
    cand = compile_one(candidate, source, cand_wasm, mode)
    if ref.returncode != 0:
        if ref.returncode < 0:
            raise Failure(f"{name} wasi={mode}: reference terminated by signal {-ref.returncode}")
        raise Failure(f"{name} wasi={mode}: reference rejected ({ref.returncode}): {first_line(ref.stderr)}")
    if not ref_wasm.is_file():
        raise Failure(f"{name} wasi={mode}: reference reported success without a binary")
    ok, detail = validate(wasm_tools, ref_wasm)
    if not ok:
        raise Failure(f"{name} wasi={mode}: wasm-tools rejected reference binary: {detail}")
    expected = name in EXPECTED_DIFFERENCES and mode in EXPECTED_DIFFERENCES[name]["diagnostic"]
    if cand.returncode != 0:
        require_expected_rejection(name, mode, cand)
        return "expected-difference"
    if not cand_wasm.is_file():
        raise Failure(f"{name} wasi={mode}: candidate reported success without a binary")
    if expected:
        raise Failure(f"{name} wasi={mode}: expected difference is stale, candidate accepted")
    reference_data = ref_wasm.read_bytes()
    candidate_data = cand_wasm.read_bytes()
    if core_sections(reference_data) != core_sections(candidate_data):
        raise Failure(f"{name} wasi={mode}: non-custom sections differ")
    wat_skipped = set()
    for label, wasm in (("reference", ref_wasm), ("candidate", cand_wasm)):
        ok, detail = validate(wasm_tools, wasm)
        if not ok:
            raise Failure(f"{name} wasi={mode}: wasm-tools rejected {label} binary: {detail}")
        wat = work / f"{name}.{label}.wat"
        compiled = compile_one(reference if label == "reference" else candidate, source, wat, mode, fmt="wat", reference=label == "reference")
        if compiled.returncode != 0:
            raise Failure(f"{name} wasi={mode}: {label} WAT failed: {first_line(compiled.stderr)}")
        if not wat.is_file():
            raise Failure(f"{name} wasi={mode}: {label} reported WAT success without output")
        roundtrip = work / f"{name}.{label}.roundtrip.wasm"
        ok, detail, returncode = assemble_wat(wasm_tools, wat, roundtrip)
        if not ok:
            if require_wat_skip(name, mode, label, returncode, detail):
                wat_skipped.add(label)
                continue
        ok, detail = validate(wasm_tools, roundtrip)
        if not ok:
            raise Failure(f"{name} wasi={mode}: wasm-tools rejected {label} WAT reassembly: {detail}")
    for label in ("reference", "candidate"):
        if name in WAT_PARSE_SKIPS[mode][label] and label not in wat_skipped:
            raise Failure(f"{name} wasi={mode}: {label} WAT skip is stale")
    return "wat-skip" if wat_skipped else "ok"


def run_suite(args):
    cases = verify_default_cache() if args.source_dir is None else verify_cases(args.source_dir)
    reference = require_executable(pathlib.Path(args.reference), "reference compiler")
    candidate = require_executable(pathlib.Path(args.compiler), "candidate compiler")
    wasm_tools = require_executable(pathlib.Path(args.wasm_tools), "wasm-tools")
    total = 0
    expected = 0
    with tempfile.TemporaryDirectory(prefix="wax-wasmoo-run-") as temp:
        root = pathlib.Path(temp)
        for mode in ("false", "true"):
            work = root / f"wasi-{mode}"
            work.mkdir()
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


def selftest():
    with tempfile.TemporaryDirectory(prefix="wax-wasmoo-selftest-") as temp:
        copied = pathlib.Path(temp) / "wasmoo"
        shutil.copytree(WASMOO_DIR, copied)
        tampered = copied / "io.wax"
        tampered.write_bytes(tampered.read_bytes() + b"\n")
        try:
            verify_cases(copied)
        except Failure:
            pass
        else:
            raise Failure("selftest: source digest tampering was not detected")
    wrong_signal = subprocess.CompletedProcess([], -6, b"", b"")
    try:
        require_expected_rejection("unix", "false", wrong_signal)
    except Failure:
        pass
    else:
        raise Failure("selftest: signal was accepted as an expected rejection")
    wrong_diagnostic = subprocess.CompletedProcess([], 1, b"", b"error: unrelated\n")
    try:
        require_expected_rejection("unix", "true", wrong_diagnostic)
    except Failure:
        pass
    else:
        raise Failure("selftest: unrelated diagnostic was accepted")
    for injected in (("domain", "false", "reference", -6, ""), ("domain", "false", "reference", 1, "error: unrelated")):
        try:
            require_wat_skip(*injected)
        except Failure:
            pass
        else:
            raise Failure("selftest: invalid WAT parser result was accepted")
    if "effect" not in WAT_PARSE_SKIPS["false"]["reference"]:
        raise Failure("selftest: reference WAT skip disappeared")
    print("selftest ok: source digests, signal/diagnostic guards, and side-specific WAT parser decisions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("fetch")
    commands.add_parser("selftest")
    run = commands.add_parser("run")
    run.add_argument("--compiler", required=True, help="candidate compiler executable")
    run.add_argument("--reference", default=str(SIL_TOOLS / "wax-0.3.0/wax"))
    run.add_argument("--wasm-tools", default=str(SIL_TOOLS / "wasm-tools-1.262.0/wasm-tools"))
    run.add_argument("--source-dir", type=pathlib.Path)
    args = parser.parse_args()
    try:
        if args.command == "fetch":
            fetch_source()
        elif args.command == "selftest":
            verify_default_cache()
            selftest()
        else:
            run_suite(args)
    except Failure as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
