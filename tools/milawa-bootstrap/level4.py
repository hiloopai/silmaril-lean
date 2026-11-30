#!/usr/bin/env python3
"""Reconstruct the pinned Milawa Level 4 switch in an external scratch directory."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

import first_switch as first
import level3


HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "level4.json").read_text())
INDEX = "Proofs/level4.events"
SWITCH = b"(SWITCH LEVEL4.PROOFP)"
FIDELITY = b"(VERIFY INSTALL-NEW-PROOFP-LEVEL4.PROOFP "
CONTROL_PATH = "Proofs/standardize-negative-control.proof"
CONTROL_FORMULA = "(PEQUAL* (NOT X) (NOT X))"
CONTROL_PROOF = f"(CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR {CONTROL_FORMULA})\n".encode("ascii")
CONTROL = f'(VERIFY STANDARDIZE-NEGATIVE-CONTROL {CONTROL_FORMULA} "{CONTROL_PATH}")\n'.encode("ascii")
CASES = {
    "literal": ("through-level4-literal.events", 1,
                ("5722> DEFINE DEFINITION-OF-NOT", "  does not exist:")),
    "positive": ("through-level4-restored-with-control.events", 0,
                 ("6822> VERIFY INSTALL-NEW-PROOFP-LEVEL4.PROOFP", "6823 > SWITCH LEVEL4.PROOFP",
                  "6824> VERIFY STANDARDIZE-NEGATIVE-CONTROL", first.COMPLETE)),
    "missing-fidelity": ("through-level4-missing-fidelity.events", 1,
                         ("6822 > SWITCH LEVEL4.PROOFP", "  The fidelity claim has not been proven")),
    "predecessor-control": ("level4-predecessor-control.events", 1,
                            ("6822> VERIFY INSTALL-NEW-PROOFP-LEVEL4.PROOFP",
                             "6823> VERIFY STANDARDIZE-NEGATIVE-CONTROL", "  The proof was rejected")),
}


def check_sources(milawa):
    for name, digest in PINS["sources"].items():
        first.expect_digest(milawa / name, digest)


def generate(milawa, work, jobs, env):
    if milawa.is_relative_to(first.HERE.parents[1]) or any(char.isspace() for char in str(milawa)):
        raise ValueError("use an external ACL2 checkout with a whitespace-free path")
    if jobs < 1:
        raise ValueError("--jobs must be positive")
    check_sources(milawa)
    level3.audit(milawa, work)
    acl2 = milawa / "ACL2"
    (milawa / "Proofs/level4").mkdir(exist_ok=True)
    make = ["make", "SHELL=/bin/bash", f"ACL2={milawa.parents[2] / 'saved_acl2'}"]
    first.run(make + [f"-j{jobs}", "acl2-images/level4-symmetry"], acl2, work / "image.log", env)
    targets = re.findall(r"^(bootstrap/level4/[^\s]+\.mpcert) :",
                         (acl2 / "Makefile-pdeps").read_text(), re.MULTILINE)
    if len(targets) != 18 or len(set(targets)) != 18:
        raise ValueError("expected eighteen Level 4 provisional targets")
    first.run(make + [f"-j{jobs}", *targets], acl2, work / "generate.log", env)


def lisp_path(path):
    return '"' + str(path).replace("\\", "\\\\").replace('"', '\\"') + '"'


def context(milawa, work, env):
    if milawa.is_relative_to(first.HERE.parents[1]):
        raise ValueError("use an external ACL2 checkout")
    check_sources(milawa)
    book = milawa / "ACL2/bootstrap/level4"
    env = {**env, "ACL2_CUSTOMIZATION": "NONE"}
    image = ["../../acl2-images/level4-symmetry"]
    # Re-expand the repeated admission with a distinct local value-triple so ACL2
    # executes its local proof work. Save the two objects only into this workspace.
    marker = "(%autoadmit definition-of-not)\n"
    original = (book / "clause-basics.lisp").read_text(encoding="ascii")
    if original.count(marker) != 1:
        raise ValueError("unexpected duplicate autoadmit site")
    prefix = original.split(marker)[0] + marker
    input_text = '(in-package "MILAWA")\n(%saving nil)\n' + prefix + f"""
(ACL2::make-event
 (ACL2::value
  (ACL2::append (%autoadmit-fn 'definition-of-not (ACL2::w ACL2::state))
                '((local (ACL2::value-triple :milawa-level4-context-audit))))))
(ACL2::make-event
 (let* ((world (ACL2::w ACL2::state))
        (goaldef (tactic.harness->goaldef world))
        (formals (logic.function-args (logic.=lhs goaldef)))
        (body (logic.=rhs goaldef))
        (measure (logic.translate (tactic.harness->goalmeasure world)))
        (obligations (logic.termination-obligations 'definition-of-not formals body measure))
        (proof (%current-adapter
                 (build.not-nil-from-t (build.equal-from-pequal (build.axiom goaldef)))
                 (tactic.harness->defs world) nil nil))
        (records (tactic.harness->thmfiles world))
        (axioms (tactic.harness->axioms world))
        (theorems (tactic.harness->thms world))
        (atbl (tactic.harness->atbl world)))
  (if (and (equal (logic.function-name (logic.=lhs goaldef)) 'definition-of-not)
           (not obligations)
           (equal (tactic.harness->current-proofp world) 'level3.proofp)
           (equal (first (car records)) 'VERIFY)
           (equal (second (car records)) 'definition-of-not)
           (equal (third (car records)) (logic.conclusion proof))
           (equal (first (second records)) 'DEFINE)
           (equal (second (second records)) 'definition-of-not)
           (memberp goaldef axioms)
           (%current-proofp proof axioms theorems atbl))
      (ACL2::prog2$ (compact-write-file nil {lisp_path(work / "admission.proofs")})
        (ACL2::prog2$ (compact-write-file proof {lisp_path(work / "theorem.proof")})
          (ACL2::value '(ACL2::value-triple :duplicate-proofs-checked))))
    (ACL2::er soft 'duplicate-audit "Unexpected duplicate proof context."))))
(ACL2::exit 44)
"""
    (work / "duplicate.lsp").write_text(input_text, encoding="utf-8")
    first.run(image, book, work / "duplicate.log", env, events=input_text.encode(), status=44,
              expected=("MILAWA !> :REDUNDANT", "MILAWA !> :DUPLICATE-PROOFS-CHECKED"))
    # Export the nonlocal records independently using the top book's import
    # order through clause-basics. The known prefix contains both duplicate paths.
    marker = '(include-book "clause-basics")\n'
    original = (book / "level4.lisp").read_text(encoding="ascii")
    if original.count(marker) != 1:
        raise ValueError("unexpected clause-basics import")
    input_text = original.split(marker)[0] + marker + f"""
(ACL2::make-event
 (let* ((world (ACL2::w ACL2::state))
        (events (thmfiles-to-events (fast-rev (tactic.harness->thmfiles world))
                                    (ACL2::get-functions-to-inline world)))
        (ACL2::state (save-list-of-objects {lisp_path(work / "included.events")} events ACL2::state)))
   (ACL2::value '(ACL2::value-triple :include-context-complete))))
(ACL2::exit 44)
"""
    (work / "include-context.lsp").write_text(input_text, encoding="utf-8")
    first.run(image, book, work / "include-context.log", env, events=input_text.encode(), status=44,
              expected=("MILAWA !> :INCLUDE-CONTEXT-COMPLETE",))
    for receipt, digest in PINS["context"].items():
        first.expect_digest(work / receipt, digest)


def event_bytes(records):
    return b"\n".join(records) + b"\n"


def stage_files(records):
    names = {INDEX}
    for event in records:
        if event.startswith((b"(DEFINE ", b"(VERIFY ")):
            match = re.search(rb' "(Proofs/[^"]+)"\)$', event)
            if match is None:
                raise ValueError("missing Level 4 proof path")
            names.add(match[1].decode("ascii"))
    return names


def audit(milawa, work, context_dir):
    check_sources(milawa)
    start, stage3 = level3.audit(milawa, work)
    predecessor = (work / "through-level3.events").read_bytes()
    raw = milawa / INDEX
    first.expect_digest(raw, PINS["index_sha256"])
    literal = list(filter(None, raw.read_bytes().splitlines()))
    if (literal.pop() != b'(FINISH "level4")' or len(literal) != 1165
            or literal[-1] != SWITCH or not literal[-2].startswith(FIDELITY)
            or sum(event.startswith(b"(SWITCH ") for event in literal) != 1):
        raise ValueError("unexpected Level 4 event tail")

    for receipt, digest in PINS["context"].items():
        first.expect_digest(context_dir / receipt, digest)
    included = list(filter(None, (context_dir / "included.events").read_bytes().splitlines()))
    if len(included) != 359 or literal[:len(included)] != included:
        raise ValueError("the independent source export differs from the literal prefix")

    proofs = work / "Proofs"
    proofs.mkdir()
    for stage in (*first.STAGES, "level3", "level4"):
        (proofs / stage).symlink_to(milawa / "Proofs" / stage, target_is_directory=True)
    (proofs / "level4-reconstructed").mkdir()
    restored = literal.copy()
    missing = set()
    for event, prior, name, receipt in PINS["repairs"]:
        old_path = f"Proofs/level4/{name}"
        new_path = f"Proofs/level4-reconstructed/{name}"
        missing.add(old_path)
        index = event - start - len(stage3) - 1
        old = f'"{old_path}"'.encode("ascii")
        if ((milawa / old_path).exists() or (milawa / old_path).is_symlink()
                or not literal[index].endswith(old + b")")
                or literal[index].replace(old, f'"Proofs/level3/{name}"'.encode("ascii"))
                != stage3[prior - start - 1]):
            raise ValueError(f"unexpected provenance for duplicate event {event}")
        shutil.copyfile(context_dir / receipt, work / new_path)
        restored[index] = literal[index].replace(old, f'"{new_path}"'.encode("ascii"))

    reference = HERE / "level4-reference.tsv"
    first.expect_digest(reference, PINS["manifest_sha256"])
    covered = set()
    expected_files = stage_files(restored)
    total = 0
    for row in reference.read_text(encoding="ascii").splitlines():
        digest, size, name = row.split("\t")
        if name in covered or name not in expected_files:
            raise ValueError(f"unexpected manifest path {name!r}")
        path = raw if name == INDEX else work / name
        actual_size = path.stat().st_size
        if actual_size != int(size):
            raise ValueError(f"{name}: byte count differs")
        first.expect_digest(path, digest)
        covered.add(name)
        total += actual_size
    if covered != expected_files or stage_files(literal) - covered != missing:
        raise ValueError("Level 4 manifest does not cover the repaired stream")
    manifest = work / "manifest.tsv"
    rows = manifest.read_bytes().splitlines() + reference.read_bytes().splitlines()
    manifest.write_bytes(event_bytes(sorted(rows, key=lambda row: row.split(b"\t")[2])))
    first.expect_digest(manifest, PINS["cumulative_manifest_sha256"])

    positive = predecessor + event_bytes(restored)
    streams = {
        "literal-level4-stage.events": event_bytes(literal),
        "through-level4-literal.events": predecessor + event_bytes(literal),
        "restored-level4-stage.events": event_bytes(restored),
        "through-level4-restored.events": positive,
        "through-level4-restored-with-control.events": positive + CONTROL,
        "through-level4-missing-fidelity.events": predecessor + event_bytes(restored[:-2] + restored[-1:]),
        "level4-predecessor-control.events": predecessor + event_bytes(restored[:-1]) + CONTROL,
        "standardize-negative-control.events": CONTROL,
        CONTROL_PATH: CONTROL_PROOF,
    }
    for name, content in streams.items():
        path = work / name
        path.write_bytes(content)
        first.expect_digest(path, PINS["streams"][name])
    print(f"Verified {len(covered)} Level 4 files ({total} bytes) and {len(restored)} events", flush=True)


def replay(milawa, work, context_dir, case, env):
    audit(milawa, work, context_dir)
    first.build_kernel(milawa, work, env)
    name, status, expected = CASES[case]
    first.check(work, "base", case, (work / name).read_bytes(), env, status=status, expected=expected)
    if case == "literal" and "Proofs/level4/admit-definition-of-not.proofs" not in (work / "literal.log").read_text():
        raise ValueError("literal failure did not name the expected missing proof")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for action in ("generate", "context", "audit", "replay"):
        sub = actions.add_parser(action)
        sub.add_argument("milawa", type=Path, help="local books/projects/milawa from the pinned ACL2 archive")
        sub.add_argument("work", type=Path, help="empty scratch directory outside the repository")
        if action == "generate":
            sub.add_argument("--jobs", type=int, default=4)
        if action in ("audit", "replay"):
            sub.add_argument("--context", type=Path, required=True, help="local level4.py context output")
        if action == "replay":
            sub.add_argument("--case", choices=CASES, required=True)
    args = parser.parse_args()
    try:
        milawa, work = args.milawa.resolve(), first.workspace(args.work)
        if args.action == "generate":
            generate(milawa, work, args.jobs, first.runtime_environment())
        elif args.action == "context":
            context(milawa, work, first.runtime_environment())
        elif args.action == "audit":
            audit(milawa, work, args.context.resolve())
        else:
            replay(milawa, work, args.context.resolve(), args.case, first.runtime_environment())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
