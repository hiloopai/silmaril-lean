#!/usr/bin/env python3
"""Decide whether main's CI run starts a Lake pool publication of its own commit.

ci.yml's `publications` job runs this after a main push's CI jobs finish. It only ever names
the commit that CI run checked (GITHUB_SHA), never a newer head that no CI has run on.
lake-publish.yml publishes the commit it is given and titles its run `Lake pool <commit>`, so
the runs of main's Lake pool say which commit each one published.

A commit is covered by a run of that exact commit that succeeded or has not finished. A
failed, cancelled or skipped run covers nothing, so a rerun of the `publications` job, or a
later CI run of that commit, starts it again.

When main's head is still this commit, it is published unless covered. When main has moved
on, the newer commit's CI run is queued behind this one, and a publication started now would
run beside its checks. So it is started only if no publication is running and none succeeded
in the last WINDOW_SECONDS: while pushes keep main's CI busy, a publication follows at most
WINDOW_SECONDS after the last one finished, plus one CI run and one publication. It still
runs beside the next CI run.

Nothing older is published after something newer. The pool's records are keyed by commit, but
its host seeds are not: two slots per repository, each publish overwriting the one published
longest ago, and a restore with no seeded ancestor taking the one published last. A commit is
therefore not published once a run of one of its descendants has succeeded or is running.
lake-publish.yml repeats that check with `--guard` when its job starts, so a manual dispatch of an
older commit fails instead.

CI calls it only after its `result` and `lean` jobs succeeded for the commit (ci.yml).
"""

import argparse
import json
import re
import subprocess
import sys
from datetime import datetime, timezone

WINDOW_SECONDS = 1800
ACTIVE = {"queued", "in_progress", "waiting", "requested", "pending"}
TITLE = re.compile(r"^Lake pool ([0-9a-f]{40})$")
SHA = re.compile(r"^[0-9a-f]{40}$")


def timestamp(text):
    stamp = datetime.fromisoformat(text.replace("Z", "+00:00"))
    if stamp.tzinfo is None:
        raise ValueError("GitHub timestamps must include a timezone")
    return stamp


def published_commit(run):
    """The commit a Lake pool run publishes: its title's, else (older runs) the commit it ran on."""
    match = TITLE.match(run.get("displayTitle") or "")
    return match[1] if match else run["headSha"]


def covering(runs):
    """The runs that succeeded or have not finished, and those still running."""
    active = [run for run in runs if run["status"] in ACTIVE]
    succeeded = [run for run in runs if run["status"] == "completed" and run["conclusion"] == "success"]
    return active, succeeded


def newer(commit, runs, relation):
    """A run that succeeded or is running for a commit that descends from `commit`, else None.

    `relation(a, b)` is GitHub's compare status of `b` against `a`: `ahead` when `b` descends
    from `a`. Main's runs publish in the order they were dispatched, and (by this check) never an
    older commit after a newer one, so the newest-first scan stops at the first ancestor.
    """
    active, succeeded = covering(runs)
    for run in sorted(active + succeeded, key=lambda r: r["createdAt"], reverse=True):
        other = published_commit(run)
        status = "identical" if other == commit else relation(commit, other)
        if status == "ahead":
            return run
        if status in ("identical", "behind"):
            return None
    return None


def decide(commit, head, runs, now, relation, window=WINDOW_SECONDS):
    """("dispatch" or "skip", reason) for this CI run's `commit`, given main's `head` and runs.

    `relation` is as for [`newer`].
    """
    if not SHA.match(commit) or not SHA.match(head):
        raise ValueError("commits must be 40 lowercase hex digits")
    active, succeeded = covering(runs)
    for run in active + succeeded:
        if published_commit(run) == commit:
            state = "is publishing" if run in active else "published"
            return "skip", f"Lake pool run {run['databaseId']} {state} {commit}."
    later = newer(commit, runs, relation)
    if later is not None:
        return "skip", (f"Lake pool run {later['databaseId']} published or is publishing "
                        f"{published_commit(later)}, which descends from {commit}; publishing "
                        "it now would put an older seed after a newer one.")
    if head == commit:
        return "dispatch", f"main is at {commit}; publishing it."
    if active:
        return "skip", (f"main is at {head}; Lake pool run {active[0]['databaseId']} is still "
                        "running, and a later CI run publishes.")
    latest = max((timestamp(run["updatedAt"]) for run in succeeded), default=None)
    if latest is not None and (now - latest).total_seconds() < window:
        return "skip", (f"main is at {head}; the pool published {int((now - latest).total_seconds())} s "
                        f"ago, under {window} s, and a later CI run publishes.")
    return "dispatch", (f"main is at {head}, but nothing has published for {window} s or more; "
                        f"publishing this run's {commit}.")


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def compare(repo, base, head):
    """GitHub's compare status of `head` against `base`: identical, ahead, behind or diverged."""
    return gh("api", f"repos/{repo}/compare/{base}...{head}", "--jq", ".status").strip()


def main_runs(repo):
    return json.loads(gh("run", "list", "--repo", repo, "--workflow", "lake-publish.yml",
                         "--branch", "main", "--limit", "50", "--json",
                         "databaseId,displayTitle,headSha,status,conclusion,createdAt,updatedAt"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--commit", required=True, help="the commit to publish")
    action_group = parser.add_mutually_exclusive_group()
    action_group.add_argument("--dispatch", action="store_true", help="start the run when decided")
    action_group.add_argument("--guard", metavar="BRANCH_HEAD",
                              help="lake-publish.yml: fail unless the commit is on the branch at "
                                   "BRANCH_HEAD and nothing newer has been published")
    parser.add_argument("--run-id", type=int, default=0, help="with --guard, this run's id")
    args = parser.parse_args()
    if not SHA.match(args.commit):
        print("::error::the commit must be 40 lowercase hex digits")
        return 1

    def relation(base, other):
        return compare(args.repo, base, other)

    if args.guard:
        status = compare(args.repo, args.commit, args.guard)
        if status not in ("identical", "ahead"):
            print(f"::error::{args.commit} is not on the branch at {args.guard} ({status})")
            return 1
        runs = [run for run in main_runs(args.repo) if run["databaseId"] != args.run_id]
        later = newer(args.commit, runs, relation)
        if later is not None:
            print(f"::error::Lake pool run {later['databaseId']} published or is publishing "
                  f"{published_commit(later)}, which descends from {args.commit}; publishing the "
                  "older commit now would put an older seed after a newer one.")
            return 1
        print(f"{args.commit} is on the branch and nothing newer is published.")
        return 0
    head = gh("api", f"repos/{args.repo}/commits/main", "--jq", ".sha").strip()
    action, reason = decide(args.commit, head, main_runs(args.repo), datetime.now(timezone.utc),
                            relation)
    print(reason)
    if action == "dispatch" and args.dispatch:
        print(gh("workflow", "run", "lake-publish.yml", "--repo", args.repo, "--ref", "main",
                 "-f", f"commit={args.commit}"), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
