#!/usr/bin/env python3
"""Transport ordered Lake targets to prove and optionally run their CI checks.

RunRequest caps each argument at 4096 characters (silmaril-lean#752).
Keep target boundaries and order so the worker can reconstruct CHECK_TARGETS.
"""

import argparse
import os
import re
import subprocess
import sys

LIMIT = 4096
HDD_KERNEL_TARGET = "+Silmaril.Machine.HDD.Thms"
PROVE_CHECK_MAKEFILE = "check: private override CHECK_BUILD_TARGETS :=\n"
PROOF_SOURCE_MAKEFILE = "check: override export CHECK_SOURCE_SET := proof\n"


def check_command(extra=""):
    return """set -e
jobs=$1; shift
make -f Makefile -f - check "CHECK_TARGETS=$*" "CHECK_JOBS=$jobs" <<'MAKE'
""" + PROVE_CHECK_MAKEFILE + extra + """MAKE
lake env python3 tests/tools/lean-hdd/test_lean_hdd.py --kernel
"""


PROVE_CHECK_COMMAND = check_command()

# The auxiliary source checks in the Makefile read none of these trees.
# Match both the Lake consumers and the unfiltered diff: scope deliberately
# excludes some inputs of those checks (scripts, specifications, fixtures).
PROOF_MODULE = re.compile(
    r"Silmaril/(?:Proofs/)?(?:SSA|Calculi|Dwarf|Numeric|Logic/(?:Lem|HOL4|Isabelle))"
    r"(?:/[A-Za-z0-9_]+)+"
)
PROOF_COMPANION = re.compile(
    r"(?:tests/(?:ssa|lem|hol4|isabelle)/[A-Za-z0-9_/-]+\.lean"
    r"|docs/(?:ssa|projects/compilers/(?:rvsdg|sea-of-nodes|ssa-v2))/[A-Za-z0-9_/-]+\.(?:md|tsv)"
    r"|docs/projects/logic/(?:lem|hol4|isabelle)[A-Za-z0-9_/-]*\.md)"
)


def isolated_proof_pr(targets):
    """Require positive evidence on the runner before narrowing worker checks."""
    if (os.environ.get("GITHUB_EVENT_NAME") != "pull_request"
            or os.environ.get("GITHUB_BASE_REF") != "main"
            or not re.fullmatch(r"refs/pull/[0-9]+/merge", os.environ.get("GITHUB_REF", ""))):
        return False
    if not targets or not all(
        t.startswith("+") and "/" not in t and PROOF_MODULE.fullmatch(t[1:].replace(".", "/"))
        for t in targets
    ):
        return False

    def git(*args):
        return subprocess.check_output(["git", *args], stderr=subprocess.DEVNULL)

    try:
        merge = git("rev-list", "--parents", "-1", "HEAD").decode("ascii").split()
        if len(merge) != 3 or merge[0] != os.environ.get("GITHUB_SHA"):
            return False
        diff = git("diff", "--raw", "-z", "--no-renames", "--no-relative", "--ignore-submodules=none",
                   merge[1], merge[0], "--").decode("ascii").split("\0")
        if diff.pop() or len(diff) % 2:
            return False
        module = False
        for entry, path in zip(diff[::2], diff[1::2]):
            # Only additions and edits of ordinary source files. A rename
            # includes a deletion, even when its destination is eligible.
            if not re.fullmatch(r":(?:000000|100644) 100644 [0-9a-f]+ [0-9a-f]+ [AM]", entry):
                return False
            if path.endswith(".lean") and PROOF_MODULE.fullmatch(path[:-5]):
                module = True
            elif not PROOF_COMPANION.fullmatch(path):
                return False
        return module and not git("status", "--porcelain", "--untracked-files=normal",
                                  "--ignore-submodules=none")
    except (OSError, subprocess.CalledProcessError, UnicodeError):
        return False


def chunks(targets, limit=LIMIT):
    chunk = []
    size = 0
    for target in targets:
        width = len(target.encode("utf-8"))
        if width > limit:
            raise ValueError(f"target exceeds the {limit}-byte argument limit: {target!r}")
        if chunk and size + 1 + width > limit:
            yield " ".join(chunk)
            chunk = []
            size = 0
        size += bool(chunk) + width
        chunk.append(target)
    if chunk:
        yield " ".join(chunk)


def run_prove_checks(targets, jobs):
    if not targets:
        raise ValueError("an empty scope must use the source-only make check")
    parts = list(chunks(targets))
    command = PROVE_CHECK_COMMAND
    if isolated_proof_pr(targets):
        command = check_command(PROOF_SOURCE_MAKEFILE)
    # The HDD kernel check runs after every nonempty scope and imports this module
    # from generated sources. Provision it without expanding the make check scope.
    build_targets = tuple(targets)
    if HDD_KERNEL_TARGET not in build_targets:
        build_targets += (HDD_KERNEL_TARGET,)
    from hiloop_common.prove import client

    submit_job = client.submit_job

    def submit(session, submission, wait=client.WAIT_SECONDS):
        if not isinstance(submission.request, client.RunRequest):
            return submit_job(session, submission, wait)

        # The pinned client retries the whole chain on JobLostError. Stop a retry
        # on the transport boundary, before it can POST checks to a new session.
        opened, prefix = session.opened, session.prefix

        def require_built_session(_request):
            if session.opened != opened or session.prefix != prefix:
                raise client.JobLostError(prefix)

        hooks = session.client.event_hooks["request"]
        hooks.append(require_built_session)
        try:
            return submit_job(session, submission, wait)
        finally:
            hooks.remove(require_built_session)

    client.submit_job = submit
    try:
        client.run(
            "bash", "-c", command, "check", str(jobs), *parts,
            build=build_targets,
            out=("build/wasm-checks.json",) if "wasm-opt" in targets else (),
        )
    finally:
        client.submit_job = submit_job


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", help="space-separated targets from make scope")
    parser.add_argument("--prove-check-jobs", type=int, choices=(2, 3, 4),
                        help="build and check these targets on prove with this many check slots")
    args = parser.parse_args()
    targets = args.targets.split()
    try:
        if args.prove_check_jobs is not None:
            run_prove_checks(targets, args.prove_check_jobs)
            return
        parts = list(chunks(targets))
    except ValueError as error:
        parser.error(str(error))
    for part in parts:
        print(part)


if __name__ == "__main__":
    sys.exit(main())
