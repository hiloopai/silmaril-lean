#!/usr/bin/env python3
"""Replay the root Lake fixture configuration in a fresh local build directory."""

import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
LAKE = os.environ.get("LAKE", "lake")
MODULE = "MultipartJsonlExample"
PAGES_DIR = Path("examples/multipart-jsonl")
SOURCE = PAGES_DIR / "source.jsonl"


def run(args, cwd, expect_failure=False, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (result.returncode != 0) != expect_failure:
        raise SystemExit(result.stdout or f"Unexpected status {result.returncode}: {args}")
    return result.stdout


def sandbox_config():
    root = tomllib.loads((ROOT / "lakefile.toml").read_text())
    # Preserve the real globs, srcDir, binary input and needs relationship.
    config = ['name = "multipartJsonlReplay"', "enableArtifactCache = false",
              "[leanOptions]", "autoImplicit = false"]
    for kind, names in (
        ("input_file", {"multipartJsonlSource"}),
        ("lean_lib", {"MultipartJsonlPages", "MultipartJsonlConcordance"}),
    ):
        tables = [table for table in root[kind] if table["name"] in names]
        if {table["name"] for table in tables} != names:
            raise SystemExit(f"Missing root Lake configuration for {names}")
        for table in tables:
            config.append(f"[[{kind}]]")
            config.extend(f"{key} = {json.dumps(value)}" for key, value in table.items())
    return "\n".join(config) + "\n"


def main():
    setup = runpy.run_path(str(ROOT / "tools/fixture-env.py"))
    planner_env = setup["root_environment"](ROOT, LAKE)
    plan_command = ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
                    "tools/multipart-jsonl/MultipartJsonlPlan.lean"]
    plan = run([*plan_command, str(SOURCE), "2", "12"], ROOT, env=planner_env)
    if plan.splitlines() != [
        "jsonl/1 jsonwire.rfc8259.lf/1", "group firstItem itemCount wireStart wireLength",
        "0 0 2 0 12", "1 2 2 12 9",
    ]:
        raise SystemExit(f"Unexpected JSONL plan:\n{plan}")

    lean_path = planner_env["LEAN_PATH"].strip().split(os.pathsep)
    with tempfile.TemporaryDirectory(prefix="multipart-jsonl-") as temp:
        sandbox = Path(temp)
        invalid = sandbox / "invalid.jsonl"
        invalid.write_bytes(b"true\n{")
        rejected = run([*plan_command, str(invalid), "2", "12"], ROOT, expect_failure=True, env=planner_env)
        if "invalidJson" not in rejected or "start := { value := 5 }" not in rejected:
            raise SystemExit(f"Unexpected JSONL rejection:\n{rejected}")
        print("Lean planner accepted the fixture and rejected invalid JSON at byte 5")

        # Expose the compiled shared library, leaving root fixture artifacts out of the path.
        lib = sandbox / ".lake/build/lib/lean"
        lib.mkdir(parents=True)
        root_build = ROOT / ".lake/build/lib/lean"
        for path in map(Path, filter(None, lean_path)):
            if path.resolve() == root_build or not path.is_dir():
                continue
            for entry in path.iterdir():
                link = lib / entry.name
                if not link.is_symlink():
                    link.symlink_to(entry.resolve())
        (lib / "Silmaril").symlink_to(root_build / "Silmaril", target_is_directory=True)
        shutil.copytree(ROOT / PAGES_DIR, sandbox / PAGES_DIR)
        (sandbox / "lakefile.toml").write_text(sandbox_config())
        (sandbox / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        artifacts = lib / MODULE
        env = dict(os.environ, LAKE_ARTIFACT_CACHE="false", LAKE_CACHE_DIR=str(sandbox / "cache"))

        def build(*targets, expect_failure=False):
            return run([LAKE, "build", "--wfail", "--no-cache", *targets],
                       sandbox, expect_failure=expect_failure, env=env)

        build(f"+{MODULE}.Consumer")
        artifacts_found = {path.stem for path in artifacts.glob("*.olean")}
        if artifacts_found != {"Page0", "Consumer"}:
            raise SystemExit(f"Unexpected selective build artifacts: {sorted(artifacts_found)}")
        print("Selective consumer built with Page0 as its only fixture import")

        build("MultipartJsonlPages", "MultipartJsonlConcordance")
        source = sandbox / SOURCE
        original = source.read_bytes()
        changed = original.replace(b"-1.20", b"-1.21")
        if len(changed) != len(original) or changed == original:
            raise SystemExit("Expected a same-length change to the fixture decimal")
        source.write_bytes(changed)
        failure = build("MultipartJsonlConcordance", expect_failure=True)
        # The same byte count and layout still pass. The exact byte proof must fail.
        if "Concordance.lean:" not in failure or "sourceBytes = " not in failure:
            raise SystemExit(f"Expected a sourceBytes_eq failure, got:\n{failure}")
        print("Same-length file-only mutation failed the exact source concordance proof")

        source.write_bytes(original)
        build("MultipartJsonlConcordance")
        print("Restoring the source passed concordance")


if __name__ == "__main__":
    main()
