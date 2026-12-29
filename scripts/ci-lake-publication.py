#!/usr/bin/env python3
"""Main's Lake pool publications: when CI starts one, when a run publishes, what CI compares with.

Publications run in their own workflow (lake-publish.yml), so the CI attempt that the time budget
and hiloop's CI duration breaker measure holds no publication. Main's CI run, once `result` and
`lean` succeeded for its commit, dispatches a publication of that exact commit (`--dispatch`):
never main's newer head, which no CI has checked. lake-publish.yml checks out the commit it is
given and titles its run `Lake pool <commit>`. Each publishing attempt runs its guard while
holding the `lake-publish` concurrency group.

A commit counts as published only when a run's step "Build and publish main's Lake outputs on
prove" succeeded for it: `hiloop-prove publish-build` exits 0 only after the worker's
`cov-lake-cache build` passed and its `put --seed` published the record and the seed. A run that
went green because the guard skipped that job publishes nothing, nor does a failed, cancelled or
replaced one.

When to dispatch. The commit is skipped when it, or a newer commit, is published or being
published. When main has moved on, publish only if no publication is running and none succeeded
in the last WINDOW_SECONDS. Main push checks and the publish job take turns on the prove
service through a shared job concurrency group. The throttle bounds how often a publication
delays checks of newer pushes.

When the guard skips. When this commit was already published, by an earlier attempt or another
run, or when a newer commit was. The pool's records, revision maps and source trees are keyed by
commit, but its host seeds are not: two slots per repository, each publish overwriting the one
published longest ago, and a restore with no seeded ancestor taking the one published last
(covalence crates/lean/cache/src/seed.rs). An older commit published after a newer one would
evict the newer seed.

What CI compares with (`--base-for`). GitHub keeps only the newest waiting CI run on main, so a
push can replace pushes whose CI never ran. A main push is compared with the newest commit that
main's CI checked (`lean` succeeded) and that was then published, when the previous tip descends
from it. A manual publication proves a strict build, not that the checks ran, so it does not
count. With no such commit in view, CI selects `lean` regardless.
"""

import argparse
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from functools import cached_property

WINDOW_SECONDS = 1800
ACTIVE = {"queued", "in_progress", "waiting", "requested", "pending"}
TITLE = re.compile(r"^Lake pool ([0-9a-f]{40})$")
SHA = re.compile(r"^[0-9a-f]{40}$")
RUN_ID = re.compile(r"[1-9][0-9]*")
JOB = "Publish main's Lake build"
STEP = "Build and publish main's Lake outputs on prove"
LEAN = "lean / check on prove"


def published(jobs):
    """Whether these jobs (all attempts of a run) include a publish step that succeeded."""
    return any(job["name"].endswith(JOB) and
               any(step["name"] == STEP and step.get("conclusion") == "success"
                   for step in job.get("steps") or ())
               for job in jobs)


def checked(jobs):
    """Whether main's full Lean and aggregate correctness checks both passed."""
    succeeded = {job["name"] for job in jobs if job.get("conclusion") == "success"}
    return {LEAN, "CI"} <= succeeded


def timestamp(text):
    return datetime.fromisoformat(text.replace("Z", "+00:00"))


class Run:
    """A Lake pool run of main: the commit it publishes, its state, and whether it published."""

    def __init__(self, commit, status, created, updated, publishes, attempt=1):
        self.commit, self.status, self.created, self.updated = commit, status, created, updated
        self._publishes = publishes
        self.attempt = attempt

    @property
    def active(self):
        return self.status in ACTIVE

    @cached_property
    def done(self):
        # A queued rerun can still have a successful receipt from its first attempt.
        return (self.status == "completed" or self.attempt > 1) and self._publishes()


def first_at_or_after(commit, runs, relation, keep, *, lookup=map):
    """The newest run that `keep` accepts for `commit` or a descendant, as (run, "same"/"newer").

    Reruns retain their creation time, which orders the search but not proven seeds.
    `relation(a, b)` is GitHub's compare status of `b` against `a`.
    Only runs `keep` accepts are compared: a failed run's title can name any 40 hex digits (a
    mistyped manual input), and comparing with a commit GitHub doesn't have fails.
    """
    def match(run):
        if not keep(run):
            return None
        status = "identical" if run.commit == commit else relation(commit, run.commit)
        if status in ("identical", "ahead"):
            return run, "same" if status == "identical" else "newer"
        return None

    ordered = sorted(runs, key=lambda r: r.created, reverse=True)
    return next((result for result in lookup(match, ordered) if result is not None), None)


def dispatch(commit, head, runs, now, relation, window=WINDOW_SECONDS):
    """("dispatch" or "skip", reason) for main CI's checked `commit`."""
    if not SHA.match(commit) or not SHA.match(head):
        raise ValueError("commits must be 40 lowercase hex digits")
    # The next eligible main push can try again. An older run should not start
    # another publication while the pool is active or fresh.
    if head != commit:
        if any(run.active for run in runs):
            return "skip", f"main is at {head}; a publication is running, and a later CI run publishes."
        latest = next((run.updated for run in sorted(runs, key=lambda r: r.updated, reverse=True)
                       if run.done), None)
        if latest is not None and (now - latest).total_seconds() < window:
            return "skip", (f"main is at {head}; the pool published {int((now - latest).total_seconds())}"
                            f" s ago, under {window} s, and a later CI run publishes.")
    else:
        # An automatic dispatch for the current head just needs deduplication for
        # its own SHA. The locked writer checks for a newer receipt again.
        runs = [run for run in runs if run.commit == commit]
    found = first_at_or_after(commit, runs, relation, lambda r: r.active or r.done)
    if found is not None:
        run, how = found
        state = "is being published" if run.active else "is published"
        what = commit if how == "same" else f"{run.commit}, which descends from {commit},"
        return "skip", f"{what} {state}."
    if head == commit:
        return "dispatch", f"main is at {commit}; publishing it."
    return "dispatch", (f"main is at {head}, but nothing has published for {window} s or more; "
                        f"publishing this run's {commit}.")


def guard_lookups(match, ordered):
    # Only the locked guard normally scans the entire history. Overlap independent
    # reads in small batches, not all 50 runs. map yields results (and raises
    # errors) in creation order, so a later match cannot mask an earlier failure.
    width = 4
    with ThreadPoolExecutor(max_workers=width) as pool:
        for start in range(0, len(ordered), width):
            yield from pool.map(match, ordered[start:start + width])


def guard(commit, attempts, runs, relation):
    """("publish" or "skip", reason) for a Lake pool run of `commit`, holding the group."""
    if not SHA.match(commit):
        raise ValueError("the commit must be 40 lowercase hex digits")
    if any(published(jobs) for jobs in attempts):
        return "skip", f"An earlier attempt of this run published {commit}."
    found = first_at_or_after(commit, runs, relation, lambda r: r.done, lookup=guard_lookups)
    if found is not None and found[1] == "same":
        return "skip", f"Another run published {commit}."
    if found is not None:
        return "skip", (f"{found[0].commit}, which descends from {commit}, is published; publishing "
                        "the older commit now would evict the newer seed.")
    return "publish", f"Publishing {commit}."


def base_for(before, runs, relation, ci_checked):
    """(base, force) for a main push whose previous tip is `before`.

    The newest published commit that main's CI checked (`ci_checked(commit)`), when `before` is it
    or descends from it. Otherwise `before`, as paths-filter does by default; with no checked and
    published commit in view, `before` and force, so CI selects `lean` regardless.
    """
    if not SHA.match(before):
        return before, True
    for run in sorted(runs, key=lambda r: r.created, reverse=True):
        if run.done and ci_checked(run.commit):
            if run.commit == before or relation(run.commit, before) == "ahead":
                return run.commit, False
    return before, True


def gh(path):
    return json.loads(subprocess.run(["gh", "api", path], check=True, capture_output=True,
                                     text=True).stdout)


def jobs_for(repo, run_id, *, latest=False):
    scope = "latest" if latest else "all"
    page = gh(f"repos/{repo}/actions/runs/{run_id}/jobs?filter={scope}&per_page=100")
    if page["total_count"] > len(page["jobs"]):
        raise RuntimeError(f"Jobs omitted for run {run_id}; cannot verify publication evidence")
    return page["jobs"]


def verified_source(repo, commit, run_id, *, trial=False):
    if not RUN_ID.fullmatch(run_id):
        return False
    run = gh(f"repos/{repo}/actions/runs/{run_id}")
    if (run["path"] != ".github/workflows/ci.yml" or run["event"] != "push"
            or run["head_branch"] != "main" or run["head_sha"] != commit):
        return False
    if trial:
        # The manual trial can wait for the whole run, including the time budget.
        if run["status"] != "completed" or run["conclusion"] != "success":
            return False
        jobs = jobs_for(repo, run_id, latest=True)
        return all([job["conclusion"] for job in jobs if job["name"] == name] == ["success"]
                   for name in (LEAN, "CI", "CI time budget / budget"))
    return checked(jobs_for(repo, run_id))


def lake_runs(repo, exclude=None, *, trial=False):
    runs = []
    workflow = "lake-trial.yml" if trial else "lake-publish.yml"
    page = gh(f"repos/{repo}/actions/workflows/{workflow}/runs?branch=main&per_page=50")
    history = page["workflow_runs"]
    for run in history:
        if run["id"] == exclude:
            continue
        match = TITLE.match(run.get("display_title") or "")

        def publishes(run_id=run["id"]):
            return published(jobs_for(repo, run_id))

        runs.append(Run(match[1] if match else run["head_sha"], run["status"],
                        timestamp(run["created_at"]), timestamp(run["updated_at"]), publishes,
                        run["run_attempt"]))
    # The workflow's branch head at creation bounds the history, even when the
    # run's selected commit is older than that head.
    truncated = page["total_count"] > len(history)
    oldest_head = (history[-1]["head_sha"] if history else "") if truncated else None
    return runs, oldest_head


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dispatch", metavar="COMMIT", help="main CI: start a publication of COMMIT")
    mode.add_argument("--guard", metavar="COMMIT", help="lake-publish.yml: decide for COMMIT")
    mode.add_argument("--base-for", metavar="BEFORE", help="CI's changes job: base for a main push")
    parser.add_argument("--branch-head", help="with --guard: the branch's head the run was given")
    parser.add_argument("--run-id", type=int, help="with --guard: this publish run")
    parser.add_argument("--checked-run", default="", help="main CI run that checked the dispatch SHA")
    parser.add_argument("--dry-run", action="store_true", help="with --dispatch: decide only")
    parser.add_argument("--output", help="GITHUB_OUTPUT")
    parser.add_argument("--trial", action="store_true", help="guard an isolated staging publication")
    args = parser.parse_args()
    if args.trial and (not args.guard or not RUN_ID.fullmatch(args.checked_run)):
        parser.error("--trial requires --guard and --checked-run")
    repo = args.repo

    def relation(base, other):
        return gh(f"repos/{repo}/compare/{base}...{other}")["status"]

    out = []
    if args.dispatch:
        head = gh(f"repos/{repo}/commits/main")["sha"]
        runs, _ = lake_runs(repo)
        action, reason = dispatch(args.dispatch, head, runs, datetime.now(timezone.utc),
                                  relation)
        print(reason)
        if action == "dispatch" and not args.dry_run:
            if not RUN_ID.fullmatch(args.checked_run):
                parser.error("--dispatch requires --checked-run")
            subprocess.run(["gh", "workflow", "run", "lake-publish.yml", "--repo", repo, "--ref",
                            "main", "-f", f"commit={args.dispatch}",
                            "-f", f"checked_run={args.checked_run}"], check=True)
    elif args.guard:
        if not SHA.match(args.guard):
            print("::error::the commit must be 40 lowercase hex digits")
            return 1
        if args.run_id is None or args.branch_head is None:
            parser.error("--guard requires --run-id and --branch-head")
        if (args.checked_run or args.guard != args.branch_head) and not verified_source(
                repo, args.guard, args.checked_run, trial=args.trial):
            print("::error::the requested commit needs a matching successful main CI check")
            return 1
        head = gh(f"repos/{repo}/commits/main")["sha"]
        status = "identical" if args.guard == head else relation(args.guard, head)
        if status not in ("identical", "ahead"):
            print(f"::error::{args.guard} is not on main at {head} ({status})")
            return 1
        runs, oldest_head = lake_runs(repo, exclude=args.run_id, trial=args.trial)
        action, reason = guard(args.guard, [jobs_for(repo, args.run_id)], runs, relation)
        if (action == "publish" and args.guard != head and oldest_head is not None
                and (not oldest_head or relation(oldest_head, args.guard) not in ("identical", "ahead"))):
            print("::error::publication history is too short to rule out a newer seed")
            return 1
        print(reason)
        out = [f"publish={'true' if action == 'publish' else 'false'}", f"commit={args.guard}"]
    else:
        def ci_checked(commit):
            runs = gh(f"repos/{repo}/actions/workflows/ci.yml/runs?head_sha={commit}&event=push"
                      "&per_page=5")["workflow_runs"]
            return any(checked(jobs_for(repo, run["id"])) for run in runs)

        try:
            runs, _ = lake_runs(repo)
            base, force = base_for(args.base_for, runs, relation, ci_checked)
            print(f"Compare with {base}" +
                  ("; no checked and published commit in view, so select Lean." if force else "."))
        except Exception as error:  # an API failure must not fail main's CI: check Lean instead
            base, force = args.base_for, True
            print(f"::warning::cannot read the publications ({error}); comparing with {base} "
                  "and selecting Lean.")
        out = [f"base={base}", f"force={'true' if force else 'false'}"]
    if args.output:
        with open(args.output, "a") as stream:
            stream.write("".join(line + "\n" for line in out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
