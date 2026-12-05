#!/usr/bin/env python3
"""Wait, briefly, until another workflow's job for the same commit has taken its turn.

Pages (pages.yml) runs on `push`, beside CI, because the Hosted CAS publish admits only `push`
tokens. Its prove build should not share the worker with CI's checks. CI's check job on main
holds the job concurrency group `main-prove-<sha>`, and Pages' build joins it. A job waiting
in a group is pending and holds no runner. This waits only until that holder has started, so
the build joins the group second: until CI's run for the commit has the job running or done,
skipped it, or finished. A missing run, or one waiting behind main's previous CI run, keeps
this polling up to --timeout. After that it lets the build go first rather than waiting on.
"""

import argparse
import json
import subprocess
import sys
import time

STARTED = {"in_progress", "completed"}


def decide(runs, jobs, job_name, elapsed, timeout, missing_grace):
    """("go" or "wait", reason) from the workflow's runs for the commit and the newest run's jobs."""
    if not runs:
        if elapsed >= missing_grace:
            return "go", f"no run for the commit after {int(elapsed)} s"
        return "wait", "no run for the commit yet"
    run = max(runs, key=lambda r: (r["run_attempt"], r["id"]))
    if run["status"] == "completed":
        return "go", f"run {run['id']} finished ({run['conclusion']})"
    for job in jobs:
        if job["name"] == job_name:
            if job["status"] in STARTED or job.get("conclusion") == "skipped":
                return "go", f"{job_name} is {job['status']} in run {run['id']}"
            break
    if elapsed >= timeout:
        return "go", f"gave up after {int(elapsed)} s; run {run['id']} is {run['status']}"
    return "wait", f"run {run['id']} is {run['status']}; {job_name} has not started"


def gh(path):
    out = subprocess.run(["gh", "api", path], check=True, capture_output=True, text=True).stdout
    return json.loads(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--workflow", required=True, help="the workflow file, such as ci.yml")
    parser.add_argument("--event", required=True)
    parser.add_argument("--sha", required=True)
    parser.add_argument("--job", required=True, help="the job's name as the jobs API lists it")
    parser.add_argument("--timeout", type=int, default=1200)
    parser.add_argument("--missing-grace", type=int, default=120)
    parser.add_argument("--interval", type=int, default=20)
    args = parser.parse_args()
    started = time.monotonic()
    while True:
        elapsed = time.monotonic() - started
        try:
            runs = gh(f"repos/{args.repo}/actions/workflows/{args.workflow}/runs"
                      f"?head_sha={args.sha}&event={args.event}&per_page=20")["workflow_runs"]
            jobs = []
            if runs:
                run = max(runs, key=lambda r: (r["run_attempt"], r["id"]))
                jobs = gh(f"repos/{args.repo}/actions/runs/{run['id']}/jobs?per_page=100")["jobs"]
        except (subprocess.CalledProcessError, KeyError, ValueError) as error:
            # An unreadable API waits like an unstarted job: the timeout still lets the build go.
            print(f"{int(elapsed)} s: could not read the runs ({error})", flush=True)
            if elapsed >= args.timeout:
                return 0
            time.sleep(args.interval)
            continue
        action, reason = decide(runs, jobs, args.job, elapsed, args.timeout, args.missing_grace)
        print(f"{int(elapsed)} s: {reason}", flush=True)
        if action == "go":
            return 0
        time.sleep(args.interval)


if __name__ == "__main__":
    sys.exit(main())
