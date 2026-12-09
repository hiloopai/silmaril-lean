#!/usr/bin/env python3
"""Generate and replay Milawa's first checker transition in a scratch directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import time


HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "sources.json").read_text())
SBCL = PINS["sbcl"]["binary"]
STAGES = ("utilities", "logic", "level2")
TOP_TARGET = "bootstrap/level2/level2.mpcert"
FIDELITY = b"(VERIFY INSTALL-NEW-PROOFP-LEVEL2.PROOFP "
SWITCH = b"(SWITCH LEVEL2.PROOFP)"
COMPLETE = "All commands have been accepted."
CONTROL_PROOF = (
    b"(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y)) "
    b"((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((AXIOM (PEQUAL* X X))))))\n"
)
CONTROL_EVENT = (
    b'(VERIFY COMMUTE-OR-CONTROL (POR* (PEQUAL* X X) (PEQUAL* Y Y)) '
    b'"Proofs/commute-or-control.proof")\n'
)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def expect_digest(path, expected):
    actual = sha256(path)
    if actual != expected:
        raise ValueError(f"{path}: SHA-256 {actual}, expected {expected}")


def workspace(path):
    path = path.resolve()
    if path.is_relative_to(HERE.parents[1]):
        raise ValueError("choose a workspace outside the repository")
    path.mkdir(parents=True, exist_ok=True)
    if any(path.iterdir()):
        raise ValueError(f"{path}: workspace must be empty")
    return path


def runtime_environment():
    for key in ("binary", "core"):
        expect_digest(Path(PINS["sbcl"][key]), PINS["sbcl"][f"{key}_sha256"])
    env = {**os.environ, "LC_ALL": "C", "SBCL_HOME": str(Path(PINS["sbcl"]["core"]).parent)}
    env.pop("SBCL_USER_ARGS", None)
    return env


def run(command, cwd, log, env, *, events=None, status=0, expected=()):
    started = time.monotonic()
    with log.open("wb") as output:
        result = subprocess.run(command, cwd=cwd, env=env, input=events,
                                stdout=output, stderr=subprocess.STDOUT)
    if result.returncode != status:
        raise ValueError(f"{log}: exit {result.returncode}, expected {status}")
    if expected:
        lines = log.read_text(errors="replace").splitlines()
        for line in expected:
            if line not in lines:
                raise ValueError(f"{log}: missing verdict line {line!r}")
    print(f"{log.name}: exit {result.returncode}, {time.monotonic() - started:.2f}s",
          flush=True)


def unpack(work, archive):
    if archive is None:
        archive = work / "acl2.tar.gz"
        subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                        "--retry", "2", PINS["acl2"]["archive_url"], "-o", str(archive)],
                       check=True)
    expect_digest(archive, PINS["acl2"]["archive_sha256"])
    with tarfile.open(archive, "r:gz") as tar:
        tar.extractall(work, filter="data")
    return work / f'acl2-{PINS["acl2"]["commit"]}'


def generate(work, archive, jobs, env):
    if any(char.isspace() for char in str(work)):
        raise ValueError("the upstream Makefile requires a workspace path without whitespace")
    root = unpack(work, archive)
    milawa = root / "books/projects/milawa"
    acl2 = milawa / "ACL2"
    run(["make", f"LISP={SBCL}"], root, work / "acl2-build.log", env)
    for stage in STAGES:
        (milawa / "Proofs" / stage).mkdir(exist_ok=True)
    make = ["make", "SHELL=/bin/bash", f"ACL2={root / 'saved_acl2'}", f"-j{jobs}"]
    run(make + [TOP_TARGET], acl2, work / "level2-build.log", env)
    deps = (acl2 / "Makefile-pdeps").read_text()
    targets = re.findall(r"^(bootstrap/(?:utilities|logic|level2)/[^\s]+\.mpcert) :",
                         deps, re.MULTILINE)
    targets.remove(TOP_TARGET)
    if len(set(targets)) != len(targets) or len(targets) != 141:
        raise ValueError("expected 141 additional provisional certification targets")
    run(make + targets, acl2, work / "prefix-build.log", env)
    audit(milawa, work)
    print(f"Milawa source and generated proofs: {milawa}")


def audit(milawa, work):
    reference = HERE / "reference.tsv"
    expect_digest(reference, PINS["reference"]["manifest_sha256"])
    found = []
    paths = set()
    total = 0
    for row in reference.read_text(encoding="ascii").splitlines():
        digest, size, name = row.split("\t")
        path = (milawa / name).resolve()
        if not path.is_relative_to(milawa / "Proofs") or name in paths:
            raise ValueError(f"invalid manifest path {name!r}")
        actual_size = path.stat().st_size
        actual_digest = sha256(path)
        if (actual_size, actual_digest) != (int(size), digest):
            raise ValueError(f"{name}: got {actual_size} bytes, SHA-256 {actual_digest}")
        found.append(f"{actual_digest}\t{actual_size}\t{name}\n")
        paths.add(name)
        total += actual_size

    events = []
    event_paths = set()
    for stage in STAGES:
        name = f"Proofs/{stage}.events"
        event_paths.add(name)
        lines = list(filter(None, (milawa / name).read_bytes().splitlines()))
        if lines.pop() != f'(FINISH "{stage}")'.encode("ascii"):
            raise ValueError(f"{name}: unexpected checkpoint")
        for event in lines:
            if event.startswith((b"(DEFINE ", b"(VERIFY ")):
                match = re.search(rb' "(Proofs/[^"]+)"\)$', event)
                if match is None:
                    raise ValueError(f"{name}: missing proof path")
                event_paths.add(match[1].decode("ascii"))
        events.extend(lines)

    switches = [index for index, event in enumerate(events) if event.startswith(b"(SWITCH ")]
    if (len(events) != 4612 or switches != [4611] or events[-1] != SWITCH
            or not events[-2].startswith(FIDELITY) or paths != event_paths):
        raise ValueError("unexpected first-switch event order or manifest coverage")

    for label, lines in (("first_switch", events), ("missing_fidelity", events[:-2] + events[-1:])):
        path = work / f"{label.replace('_', '-')}.events"
        path.write_bytes(b"\n".join(lines) + b"\n")
        expect_digest(path, PINS["reference"][f"{label}_sha256"])
    (work / "manifest.tsv").write_bytes("".join(found).encode("ascii"))
    print(f"Verified {len(paths)} files ({total} bytes) and {len(events)} events")
    return events


def build_kernel(milawa, work, env):
    source = milawa / "milawa.lsp"
    expect_digest(source, PINS["acl2"]["standalone_sha256"])
    run([SBCL, "--noinform", "--non-interactive", "--no-sysinit", "--no-userinit",
         "--eval", '(defconstant image-extension "sbcl")', "--load", str(source)],
        work, work / "kernel-build.log", env)


def check(work, image, label, events, env, *, status=0, expected=()):
    run([SBCL, "--dynamic-space-size", "8192", "--control-stack-size", "512",
         "--core", f"{image}.sbcl", "--noinform", "--disable-debugger"],
        work, work / f"{label}.log", env, events=events, status=status, expected=expected)


def write_control(work):
    (work / "Proofs").mkdir(exist_ok=True)
    proof = work / "Proofs/commute-or-control.proof"
    event = work / "commute-or-control.events"
    proof.write_bytes(CONTROL_PROOF)
    event.write_bytes(CONTROL_EVENT)
    expect_digest(proof, PINS["reference"]["control_proof_sha256"])
    expect_digest(event, PINS["reference"]["control_event_sha256"])


def smoke(work, archive, env):
    root = unpack(work, archive)
    build_kernel(root / "books/projects/milawa", work, env)
    write_control(work)
    (work / "Proofs/reflexivity.proof").write_bytes(b"(AXIOM (PEQUAL* X X))\n")
    (work / "Proofs/use-reflexivity.proof").write_bytes(b"(THEOREM (PEQUAL* X X))\n")
    check(work, "base", "save", b'(VERIFY REFLEXIVITY (PEQUAL* X X) "Proofs/reflexivity.proof")\n'
          b'(FINISH "smoke")\n', env, expected=("1> VERIFY REFLEXIVITY", "2 > FINISH smoke"))
    check(work, "smoke", "resume",
          b'(VERIFY USE-REFLEXIVITY (PEQUAL* X X) "Proofs/use-reflexivity.proof")\n',
          env, expected=("2> VERIFY USE-REFLEXIVITY", COMPLETE))
    check(work, "base", "base-rejects-control", CONTROL_EVENT, env, status=1,
          expected=("1> VERIFY COMMUTE-OR-CONTROL", "  The proof was rejected"))
    (work / "Proofs/empty.proof").write_bytes(b"NIL\n")
    check(work, "base", "premature-switch",
          b'(DEFINE LEVEL2.PROOFP (X AXIOMS THMS ATBL) (QUOTE NIL) NIL NIL "Proofs/empty.proof")\n'
          + SWITCH + b"\n", env, status=1,
          expected=("1> DEFINE LEVEL2.PROOFP", "2 > SWITCH LEVEL2.PROOFP",
                    "  The fidelity claim has not been proven"))


def replay(milawa, work, env):
    events = audit(milawa, work)
    build_kernel(milawa, work, env)
    write_control(work)
    for stage in STAGES:
        (work / "Proofs" / stage).symlink_to(milawa / "Proofs" / stage, target_is_directory=True)
    # FINISH saves the state before incrementing the display index.
    check(work, "base", "prefix", b"\n".join(events[:-2]) + b'\n(FINISH "predecessor")\n',
          env, expected=("4611 > FINISH predecessor",))
    check(work, "predecessor", "first-switch",
          events[-2] + b"\n" + SWITCH + b'\n(FINISH "successor")\n',
          env, expected=("4611> VERIFY INSTALL-NEW-PROOFP-LEVEL2.PROOFP",
                         "4612 > SWITCH LEVEL2.PROOFP", "4613 > FINISH successor"))
    check(work, "predecessor", "missing-fidelity", SWITCH + b"\n", env, status=1,
          expected=("4611 > SWITCH LEVEL2.PROOFP", "  The fidelity claim has not been proven"))
    check(work, "predecessor", "predecessor-control", CONTROL_EVENT, env, status=1,
          expected=("4611> VERIFY COMMUTE-OR-CONTROL", "  The proof was rejected"))
    check(work, "successor", "successor-control", CONTROL_EVENT, env,
          expected=("4613> VERIFY COMMUTE-OR-CONTROL", COMPLETE))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for action, help_text in (
        ("smoke", "check the pinned base runtime and synthetic controls"),
        ("generate", "build the three upstream proof stages and audit their outputs"),
        ("audit", "verify all local reconstruction hashes and emit the two event streams"),
        ("replay", "audit and check the prefix, switch and controls with the pinned standalone kernel"),
    ):
        sub = actions.add_parser(action, help=help_text)
        if action in ("audit", "replay"):
            sub.add_argument("milawa", type=Path, help="external books/projects/milawa directory")
        sub.add_argument("work", type=Path, help="empty scratch directory outside the repository")
        if action in ("smoke", "generate"):
            sub.add_argument("--archive", type=Path, help="use a local ACL2 source tarball with the pinned hash")
        if action == "generate":
            sub.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 12))

    args = parser.parse_args()
    try:
        work = workspace(args.work)
        if args.action == "audit":
            audit(args.milawa.resolve(), work)
        else:
            env = runtime_environment()
            if args.action == "generate":
                if args.jobs < 1:
                    raise ValueError("--jobs must be positive")
                generate(work, args.archive, args.jobs, env)
            elif args.action == "smoke":
                smoke(work, args.archive, env)
            else:
                replay(args.milawa.resolve(), work, env)
    except (OSError, ValueError, subprocess.CalledProcessError, tarfile.TarError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
