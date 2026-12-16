"""Replay the additive bridge modules from the repository root with pinned Lean."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys

API = Path("Silmaril/Machine/Ghidra/Varint/VexGhidra")
PROOFS = Path("Silmaril/Proofs") / API.relative_to("Silmaril")
TOPICS = ("Hom", "Calls", "Normalize", "NormalizeCalls", "Graph")
TOOLS = Path(__file__).resolve().parent


def run(*args, **kw):
    return subprocess.run(args, check=True, text=True, **kw)


def module(path):
    return ".".join(path.with_suffix("").parts)


def replay(tmp, topics):
    roots = sorted(p for base in (API, PROOFS) for topic in topics
                   for p in (base / topic).glob("*.lean"))
    built = set()

    def build(path):
        if path in built:
            return
        src = path.read_text()
        for dep in re.findall(r"^(?:public )?(?:meta )?import (Silmaril\.[\w.]+)", src, re.M):
            build(Path(dep.replace(".", "/") + ".lean"))
        obj = tmp / path.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print("Building", path, flush=True)
        run("lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o", obj, path)
        built.add(path)

    names = []
    for path in roots:
        src = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src):
            raise ValueError(f"Forbidden proof token in {path}")
        build(path)
        if path.is_relative_to(API):
            namespaces = []
            for line in src.splitlines():
                if line.startswith("namespace "):
                    namespaces.append(line.split()[1])
                elif namespaces and line.strip() == "end " + namespaces[-1]:
                    namespaces.pop()
                elif match := re.match(r"^(?:public )?theorem (\S+)", line):
                    names.append(".".join([*namespaces, match[1]]))

    # Import the check modules too, so private example proofs enter the replay.
    audit = tmp / "BridgeAudit.lean"
    audit.write_text("module\n" + "".join(f"import {module(p)}\n" for p in roots)
                     + "".join(f"#print axioms {n}\n" for n in names))
    output = run("lean", "-DautoImplicit=false", "-DwarningAsError=true", f"--root={tmp}", "-o",
                 audit.with_suffix(".olean"), audit, stdout=subprocess.PIPE).stdout
    print(output, flush=True)
    reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", output)
    if not names or sorted(n for n, _ in reports) != sorted(names):
        raise ValueError("Incomplete theorem audit")
    for name, deps in reports:
        if set(re.findall(r"[^,\s]+", deps)) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((name, deps))
    print("Fresh kernel replay of selected closure", flush=True)
    run("leanchecker", "--fresh", "BridgeAudit")
    print(f"Passed {len(roots)} bridge modules, {len(built)} total, {len(names)} public theorems")


def upstream(tmp):
    run("python3.13", "-m", "venv", tmp / "env")
    py = tmp / "env/bin/python"
    run(py, "-m", "pip", "install", "--require-hashes", "-r", TOOLS / "requirements.txt")
    run(py, "-m", "pip", "install", "networkx==3.2.1")
    cfg = tmp / "cfg.py"
    run("curl", "-fsSL", "https://raw.githubusercontent.com/angr/angr/v9.2.179/angr/analyses/cfg/cfg_base.py",
        "-o", cfg)
    test = tmp / "Test.lean"
    with test.open("w") as out:
        run(py, TOOLS / "graph_differential.py", cfg, stdout=out)
    run("lean", "-DautoImplicit=false", "-DwarningAsError=true", test)
    run(py, "-B", TOOLS / "replay_calls.py")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--auto", action="store_true", help="select automatic translation modules")
    parser.add_argument("--angr-python", help="Python executable in the separate AutoPV angr environment")
    args = parser.parse_args()
    if args.angr_python and not (args.auto and args.upstream):
        parser.error("--angr-python requires --auto --upstream")
    version = Path("lean-toolchain").read_text().strip().split(":")[-1]
    if version not in run("lean", "--version", stdout=subprocess.PIPE).stdout:
        raise SystemExit("Use the pinned Lean toolchain")
    with tempfile.TemporaryDirectory() as directory:
        os.environ["LEAN_PATH"] = directory
        if args.auto:
            replay(Path(directory), ("Auto", "AutoCalls", "AutoFlat", "AutoPV", "AutoVP", "AutoVPIO"))
            for topic, driver, tests in [
                ("auto-pv", "Export", ("test.py", "test_sleigh.py")),
                ("auto-vp", "Main", ("test.py", "test_lift.py", "test_calls.py")),
            ]:
                folder = TOOLS.parent / topic
                run("lean", "-DautoImplicit=false", "-DwarningAsError=true", folder / (driver + ".lean"))
                if args.upstream:
                    for test in tests:
                        run(sys.executable, "-B", folder / test)
                        if args.angr_python and topic == "auto-pv":
                            print("Direct angr execution:", test, flush=True)
                            run(args.angr_python, "-B", folder / test,
                                env={**os.environ, "AUTOPV_ANGR": "1"})
        else:
            replay(Path(directory), TOPICS)
        if args.upstream and not args.auto:
            upstream(Path(directory))
