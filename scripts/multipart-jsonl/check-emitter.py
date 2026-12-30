#!/usr/bin/env python3
"""Check emitted modules in fresh Lake workspaces, with an optional multi-size report."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
LAKE = os.environ.get("LAKE", "lake")
MODULE = "JsonlReplay"
LEAN = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
BUILD = [LAKE, "build", "--wfail", "--no-cache"]
ROWS = b'"\xc3\xa9"\r\n-1.20\n{"k":[true,null,{"x":"\\uD800"}],"k":0}\nnull\n'
HIGH_BOUND = b"true\n" * 63 + b'"' + b"x" * 62 + b'"\n' + b"false\n" * 64


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(args, cwd=ROOT, *, env, reject=None):
    start = perf_counter()
    result = subprocess.run(args, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    seconds = round(perf_counter() - start, 4)
    if reject is None:
        require(result.returncode == 0, result.stdout or f"Failed: {args}")
    else:
        require(result.returncode != 0 and reject in result.stdout,
                f"Expected {reject!r} from {args}:\n{result.stdout}")
    return seconds, result.stdout


def prepare_emitter(env, *, report):
    # Only the emitter runs in the fixed root project. Never pass its Lake
    # environment to the fresh workspaces: they must resolve their own modules.
    if report:
        # Keep including Lake startup in the optional benchmark's emit timings.
        _, lean_path = run([LAKE, "env", "printenv", "LEAN_PATH"], env=env)
        command = [LAKE, "env", *LEAN]
    else:
        setup = runpy.run_path(str(ROOT / "tools/fixture-env.py"))
        env = setup["root_environment"](ROOT, LAKE, env=env, timeout=300)
        lean_path = env["LEAN_PATH"]
        command = LEAN

    def emit(source, output, limits=("2", "44"), label="Replay", reject=None):
        return run([*command, "--run", "tools/multipart-jsonl/MultipartJsonlEmit.lean",
                    str(source), str(output), label, *limits], env=env, reject=reject)

    return emit, list(map(Path, filter(None, lean_path.strip().split(os.pathsep))))


def bootstrap(output, lean_path):
    # Lake builds this workspace's modules. Use prebuilt, pinned shared imports,
    # excluding the root project's own example artifacts from the search path.
    lib = output / ".lake/build/lib/lean"
    lib.mkdir(parents=True)
    root_build = ROOT / ".lake/build/lib/lean"
    for path in lean_path:
        if path == root_build:
            (lib / "Silmaril").symlink_to(path / "Silmaril", target_is_directory=True)
        elif path.is_dir():
            for entry in path.iterdir():
                link = lib / entry.name
                if not link.is_symlink():
                    link.symlink_to(entry)
    (output / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())


def oleans(output):
    return {file.stem: file for file in
            sorted((output / ".lake/build/lib/lean" / MODULE).glob("*.olean"))}


def generated(output):
    return {str(path.relative_to(output)): path.read_bytes()
            for path in sorted([output / "lakefile.toml", *(output / MODULE).glob("*.lean")])}


def no_budget_overrides(snapshot):
    require(all(b"maxRecDepth" not in body and b"maxHeartbeats" not in body
                for body in snapshot.values()), "Generated code overrides a Lean budget")


def consumer(output, coefficient):
    (output / MODULE / "Consumer.lean").write_text(f"""module

import {MODULE}.Page0

open Silmaril.Formats.Multipart

example : {MODULE}.Page0.page.tokens.get? 0 =
    some (⟨⟨0⟩, ⟨⟨0⟩, 5⟩, true, .scalar (some (.string [233]))⟩ : Jsonl.Record) := rfl

example : {MODULE}.Page0.page.tokens.get? 1 =
    some (⟨⟨1⟩, ⟨⟨6⟩, 5⟩, true, .scalar (some (.number ⟨true, {coefficient}, -2⟩))⟩ :
      Jsonl.Record) := rfl

example : Jsonl.parse {MODULE}.Page0.page.group.firstItem {MODULE}.Page0.page.group.wire.start
    {MODULE}.Page0.page.wire = .ok {MODULE}.Page0.page.records := {MODULE}.Page0.page.decoded
""", encoding="utf-8")
    with (output / "lakefile.toml").open("a", encoding="utf-8") as config:
        config.write(f'\n[[lean_lib]]\nname = "Readback"\nglobs = ["{MODULE}.Consumer"]\n')


def reduce(output, env, imports, commands, expected):
    # Invoke Lean without -o. Wall time includes process startup and imports.
    (output / "Reduce.lean").write_text(
        "module\n\n" + "\n".join(f"import {MODULE}.{name}" for name in imports)
        + "\n\nopen Silmaril.Formats.Multipart\n"
        + commands + "\n", encoding="utf-8")
    elapsed, stdout = run([LAKE, "env", *LEAN, "Reduce.lean"], output, env=env)
    require(stdout.splitlines() == expected, f"Unexpected reduction:\n{stdout}")
    return elapsed


def check_selected(selected, env, lookup):
    consumer(selected, 120)
    one_build, _ = run([*BUILD, "Readback"], selected, env=env)
    one_oleans = oleans(selected)
    require(set(one_oleans) == {"Page0", "Consumer"}, f"Selective closure: {one_oleans}")
    one_reduce = reduce(selected, env, ["Page0"], lookup, ["some 6"])
    return one_build, one_oleans, one_reduce


def check_all(all_pages, env, lookup, wire, repeats):
    index_build, _ = run([*BUILD, f"+{MODULE}.Index"], all_pages, env=env)
    require(set(oleans(all_pages)) == {"Index"}, "Index loaded page modules")
    pages_build, _ = run([*BUILD, "Pages"], all_pages, env=env)
    pages = [f"Page{i}" for i in range(2 * repeats)]
    require(set(oleans(all_pages)) == {"Index", *pages}, "Unexpected Pages closure")
    witness_build, _ = run([*BUILD, "Concordance"], all_pages, env=env)
    all_oleans = oleans(all_pages)
    require(set(all_oleans) == {"Index", "Concordance", *pages}, "Unexpected Concordance closure")
    all_reduce = reduce(all_pages, env, ["Concordance"], f"""{lookup}
#reduce {MODULE}.capturedSize
#reduce ({MODULE}.pageBytes.take 8).map UInt8.toNat

example : {MODULE}.sourceBytes = {MODULE}.pageBytes := {MODULE}.sourceBytes_eq
example : {MODULE}.sourceBytes.length = {len(wire)} := {MODULE}.sourceLength_eq
example : {MODULE}.manifest.groups = {MODULE}.checkedGroups := {MODULE}.manifestGroups_eq
example : Jsonl.GroupSequence 0 {len(pages)} 0 {4 * repeats} {MODULE}.manifest.groups :=
  {MODULE}.manifestGroups_contiguous
example : ({MODULE}.sourceBytes.take 8).map UInt8.toNat = {list(wire[:8])} := by
  rw [{MODULE}.sourceBytes_eq]
  rfl
""", ["some 6", str(len(wire)), str(list(wire[:8]))])
    return pages, index_build, pages_build, witness_build, all_oleans, all_reduce


def check_case(sandbox, env, emit, lean_path, repeats, *, edges=None, extra=None):
    source = sandbox / 'source "é" \\ rows.jsonl'
    wire = (ROWS * repeats)[:-1]
    source.write_bytes(wire)
    selected = sandbox / "selected"
    all_pages = sandbox / "all"
    emission, _ = emit(source, selected)
    emit(source, all_pages)
    snapshot = generated(selected)
    require(snapshot == generated(all_pages), "Repeated generations differ")
    no_budget_overrides(snapshot)
    for output in (selected, all_pages):
        bootstrap(output, lean_path)

    lookup = f"#reduce ({MODULE}.Page0.page.tokens.get? 1).map (·.text.start.value)"
    # In wide checks the two fresh workspaces can read the same immutable
    # input in parallel. Join before any mutation; keep report timings serial.
    if extra is not None:
        selected_env = dict(env, LAKE_CACHE_DIR=str(sandbox / "selected-cache"))
        reader = extra.submit(check_selected, selected, selected_env, lookup)
        complete = check_all(all_pages, env, lookup, wire, repeats)
        selective = reader.result()
    else:
        selective = check_selected(selected, env, lookup)
        complete = check_all(all_pages, env, lookup, wire, repeats)
    one_build, one_oleans, one_reduce = selective
    pages, index_build, pages_build, witness_build, all_oleans, all_reduce = complete

    report = {
        "rows": 4 * repeats,
        "wire_bytes": len(wire),
        "wire_sha256": hashlib.sha256(wire).hexdigest(),
        "pages": len(pages),
        "emitted_source_bytes": sum(map(len, snapshot.values())),
        "seconds": {"emit": emission, "one_page_consumer": one_build, "index": index_build,
                    "remaining_pages": pages_build, "concordance": witness_build,
                    "reduce_one": one_reduce, "reduce_all": all_reduce},
        "public_olean_bytes": {
            "selected": {name: path.stat().st_size for name, path in one_oleans.items()},
            "all": {name: path.stat().st_size for name, path in all_oleans.items()},
        },
    }
    # Only the initial readbacks overlap the edge checks. Require their
    # verdict before mutating inputs or printing any case successes.
    if edges is not None:
        edges.result()
    check_index_mutations(all_pages, env, len(pages))
    if repeats == 1:
        check_mutation(sandbox, source, wire, all_pages, env, emit, lean_path, snapshot)
    return report


def check_index_mutations(output, env, pages):
    index = output / MODULE / "Index.lean"
    original = index.read_text(encoding="utf-8")
    producers = {name: path.stat().st_mtime_ns for name, path in oleans(output).items()
                 if name.startswith("Page")}
    for before, after, diagnostic in (
        ("groups := manifestGroups", "groups := []", "manifest.groups = manifestGroups"),
        ("groups := manifestGroups", "groups := groupRef0 :: manifestGroups",
         "manifest.groups = manifestGroups"),
        ("refs0_1 ++ refs1_1", "refs1_1 ++ refs0_1", "refs1_1 = checkedRefs0_1"),
        (f"`{MODULE}.Page0", f"`{MODULE}.Page1", "groupRef0 ="),
    ):
        require(original.count(before) == 1, f"Expected one index mutation site: {before}")
        index.write_text(original.replace(before, after), encoding="utf-8")
        run([*BUILD, f"+{MODULE}.Index"], output, env=env)
        run([*BUILD, "Concordance"], output, env=env, reject=diagnostic)
    index.write_text(original, encoding="utf-8")
    run([*BUILD, "Concordance"], output, env=env)
    require(all(oleans(output)[name].stat().st_mtime_ns == stamp
                for name, stamp in producers.items()), "Index-only edit rebuilt a page")
    print(f"{pages} pages: concordance rejected missing, extra, reordered and changed manifest entries.",
          flush=True)


def check_mutation(sandbox, source, wire, old, env, emit, lean_path, snapshot):
    # Check the unaffected page's exact absolute ranges and typed, ordered object.
    check = old / "Check.lean"
    check.write_text(f"""module

import {MODULE}.Page1

open Silmaril.Formats.Multipart

example : {MODULE}.Page1.page.tokens.get? 0 = some (⟨⟨2⟩, ⟨⟨12⟩, 38⟩, true,
    .map (.objCons [107]
      (.list (.cons (.scalar (some (.bool true))) (.cons (.scalar none)
        (.cons (.map (.objCons [120] (.scalar (some (.string [55296]))) .objNil)) .nil))))
      (.objCons [107] (.scalar (some (.number ⟨false, 0, 0⟩))) .objNil))⟩ : Jsonl.Record) := rfl

example : {MODULE}.Page1.page.tokens.get? 1 =
    some (⟨⟨3⟩, ⟨⟨51⟩, 4⟩, false, .scalar none⟩ : Jsonl.Record) := rfl
""", encoding="utf-8")
    run([LAKE, "env", *LEAN, check.name], old, env=env)
    producers = {name: path.stat().st_mtime_ns for name, path in oleans(old).items()
                 if name != "Concordance"}
    changed = wire.replace(b"-1.20", b"-1.21", 1)
    require(changed != wire and len(changed) == len(wire), "Expected a same-length source edit")
    for edited, diagnostic in (
        (changed, "source6_5 = Page0.wire6_5"),
        (wire[:-1], "capturedSize = manifest.source.byteCount"),
        (wire + b" ", "capturedSize = manifest.source.byteCount"),
    ):
        source.write_bytes(edited)
        run([*BUILD, "Concordance"], old, env=env, reject=diagnostic)
        require(generated(old) == snapshot, "Source-only edit changed the generated modules")
        require(all(oleans(old)[name].stat().st_mtime_ns == stamp
                    for name, stamp in producers.items()), "Source-only edit rebuilt producers")
        source.write_bytes(wire)
        run([*BUILD, "Concordance"], old, env=env)
    source.write_bytes(changed)

    fresh = sandbox / "regenerated"
    emit(source, fresh)
    updated = generated(fresh)
    require(updated.keys() == snapshot.keys(), "Same-length edit changed the module layout")
    require([path for path in snapshot if snapshot[path] != updated[path]] == [f"{MODULE}/Page0.lean"],
            "Expected only Page0's literal data to change")
    bootstrap(fresh, lean_path)
    consumer(fresh, 121)
    run([*BUILD, "Readback", "Concordance"], fresh, env=env)
    print("Same-length edit failed a slice equality, and truncation and trailing bytes failed EOF equality. "
          "Explicit regeneration and rebuild checked the changed decimal.")


def check_high_bound(sandbox, env, emit, lean_path):
    source = sandbox / "high-bound.jsonl"
    source.write_bytes(HIGH_BOUND)
    output = sandbox / "high-bound"
    emission, _ = emit(source, output, limits=("64", "512"))
    snapshot = generated(output)
    no_budget_overrides(snapshot)
    bootstrap(output, lean_path)
    page, _ = run([*BUILD, f"+{MODULE}.Page0"], output, env=env)
    require(set(oleans(output)) == {"Page0"}, "High-bound page imported another generated module")
    all_build, _ = run([*BUILD, "Pages", "Concordance"], output, env=env)
    required = {"Page0", "Page1", "Index", "Concordance"}
    files = oleans(output)
    require(set(files) == required, f"Unexpected high-bound closure: {files}")
    readback = reduce(output, env, ["Concordance"], f"""
#reduce {MODULE}.Page0.page.group.itemCount
#reduce {MODULE}.Page1.page.group.wire.start.value
#reduce {MODULE}.capturedSize

example : {MODULE}.sourceBytes.length = 764 := {MODULE}.sourceLength_eq
example : {MODULE}.sourceBytes = {MODULE}.pageBytes := {MODULE}.sourceBytes_eq
example : Jsonl.GroupSequence 0 2 0 128 {MODULE}.manifest.groups :=
  {MODULE}.manifestGroups_contiguous
example : {MODULE}.Page0.page.records.head?.map (·.text.start.value) = some 0 := rfl
example : {MODULE}.Page0.row63.text = ⟨⟨315⟩, 64⟩ := rfl
example : (match {MODULE}.Page0.row63.value with
    | .scalar (some (.string units)) => units.take 3
    | _ => []) = [120, 120, 120] := rfl
""", ["64", "380", "764"])
    return {
        "rows": 128, "wire_bytes": len(HIGH_BOUND), "pages": 2, "max_items": 64,
        "max_wire_bytes": 512, "wire_sha256": hashlib.sha256(HIGH_BOUND).hexdigest(),
        "seconds": {"emit": emission, "page0": page, "remaining_and_concordance": all_build,
                    "readback": readback},
        "public_olean_bytes": {name: path.stat().st_size for name, path in files.items()},
    }


def check_invalid_rows(source, rejected, emit):
    for wire, limits, diagnostic in (
        (b'true\n"\xc3\xa9"\r\n', ("9", "5"), "item 1 occupies 6 wire bytes"),
        (b"true\n{", ("9", "8"), "item 1 at text bytes [5, 6):"),
        (b"true\n\n", ("9", "8"), "item 1 at text bytes [5, 5):"),
    ):
        source.write_bytes(wire)
        emit(source, rejected, limits=limits, reject=diagnostic)
        require(not rejected.exists(), "Rejected input produced output")


def check_edges(sandbox, env, emit, lean_path, *, extra=None):
    source = sandbox / "edge.jsonl"
    rejected = sandbox / "rejected"
    invalid = None
    if extra is None:
        check_invalid_rows(source, rejected, emit)
    else:
        invalid = extra.submit(check_invalid_rows, sandbox / "invalid.jsonl", sandbox / "invalid-output", emit)
    source.write_bytes(b"")
    emit(source, rejected, limits=("0", "8"), reject="must both be positive")
    require(not rejected.exists(), "Rejected input produced output")
    emit(source, rejected, label="../escape", reject="ASCII letters or digits")
    require(not rejected.exists(), "Unsafe label produced output")

    empty = sandbox / "empty"
    emit(source, empty)
    snapshot = generated(empty)
    link = sandbox / "already-exists"
    link.symlink_to(empty, target_is_directory=True)
    emit(source, link, reject="already exists")
    require(generated(empty) == snapshot, "Existing output was modified")
    bootstrap(empty, lean_path)
    run([*BUILD, "Pages", "Concordance"], empty, env=env)
    require(set(oleans(empty)) == {"Index", "Concordance"}, "Empty input produced page modules")

    source.write_bytes(b"true\nnull")
    capped = sandbox / "byte-cap"
    emit(source, capped, limits=("9", "5"))
    require({path.name for path in (capped / MODULE).glob("Page*.lean")} == {"Page0.lean", "Page1.lean"},
            "Byte cap did not split two otherwise eligible records")
    if invalid is not None:
        invalid.result()
    print("Over-limit rows, malformed and blank lines, zero bounds, unsafe labels, existing output, "
          "byte-only splits and empty input checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="run 4, 32 and 128 rows and write JSON measurements")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="multipart-jsonl-emit-") as temp:
        sandbox = Path(temp)
        env = dict(os.environ, LAKE_ARTIFACT_CACHE="false", LAKE_CACHE_DIR=str(sandbox / "cache"),
                   LEAN_NUM_THREADS="1")
        emit, shared = prepare_emitter(env, report=bool(args.report))
        # In wide checks use one extra lane for invalid rows then selective
        # readback. Neither waits for the other lanes. Join before cleanup.
        wide = not args.report and int(env.get("CHECK_JOBS", "1")) >= 8
        with ThreadPoolExecutor(max_workers=1) as pool, ThreadPoolExecutor(max_workers=1) as worker:
            extra = worker if wide else None
            edges = high = None
            if args.report:
                check_edges(sandbox, env, emit, shared)
            else:
                edge_env = dict(env, LAKE_CACHE_DIR=str(sandbox / "edge-cache"))
                edges = pool.submit(check_edges, sandbox, edge_env, emit, shared, extra=extra)
                high_env = dict(env, LAKE_CACHE_DIR=str(sandbox / "high-cache"))
                high = pool.submit(check_high_bound, sandbox, high_env, emit, shared)
            cases = []
            for repeats in (1, 8, 32) if args.report else (1,):
                directory = sandbox / f"rows-{4 * repeats}"
                directory.mkdir()
                cases.append(check_case(directory, env, emit, shared, repeats, edges=edges, extra=extra))
                print(f"{4 * repeats} rows: byte-identical generation, selective consumer, "
                      "all pages, concordance and kernel reductions passed.", flush=True)
            high_bound = high.result() if high else check_high_bound(sandbox, env, emit, shared)
        print("High-bound case passed at default Lean settings (128 rows, 2 pages, 764 bytes).", flush=True)
        if args.report:
            _, lean_version = run([LAKE, "env", "lean", "--version"], env=env)
            report = {"lean": lean_version.strip(), "platform": platform.platform(),
                      "lean_threads": 1, "max_items": 2, "max_wire_bytes": 44, "cases": cases,
                      "high_bound": high_bound}
            args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
