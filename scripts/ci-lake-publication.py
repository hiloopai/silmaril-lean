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


def decide(commit, head, runs, now, window=WINDOW_SECONDS):
    """("dispatch" or "skip", reason) for this CI run's `commit`, given main's `head` and runs."""
    if not SHA.match(commit) or not SHA.match(head):
        raise ValueError("commits must be 40 lowercase hex digits")
    active = [run for run in runs if run["status"] in ACTIVE]
    succeeded = [run for run in runs if run["status"] == "completed" and run["conclusion"] == "success"]
    for run in active + succeeded:
        if published_commit(run) == commit:
            state = "is publishing" if run in active else "published"
            return "skip", f"Lake pool run {run['databaseId']} {state} {commit}."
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--commit", required=True, help="the commit this CI run checked")
    parser.add_argument("--dispatch", action="store_true", help="start the run when decided")
    args = parser.parse_args()
    head = gh("api", f"repos/{args.repo}/commits/main", "--jq", ".sha").strip()
    runs = json.loads(gh("run", "list", "--repo", args.repo, "--workflow", "lake-publish.yml",
                         "--branch", "main", "--limit", "50", "--json",
                         "databaseId,displayTitle,headSha,status,conclusion,createdAt,updatedAt"))
    action, reason = decide(args.commit, head, runs, datetime.now(timezone.utc))
    print(reason)
    if action == "dispatch" and args.dispatch:
        print(gh("workflow", "run", "lake-publish.yml", "--repo", args.repo, "--ref", "main",
                 "-f", f"commit={args.commit}"), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
