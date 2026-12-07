#!/usr/bin/env python3
"""Check and summarize the direct dependencies of Silmaril's ci-green job."""

import json
import os


LANES = ("lean", "probes", "environments", "rust", "project", "wast-oracle", "wax-conformance")
SCOPED_EVENTS = ("pull_request", "push")


def verdict(needs, event, seed=False):
    """Only an explicit false route or a manual seed's budget may be skipped."""
    routes = needs.get("changes", {}).get("outputs", {})
    failures = []
    if event == "merge_group":
        for flag in (*LANES, "wax-full-text"):
            if routes.get(flag) != "true":
                failures.append(f"merge group did not select {flag}")
    elif event in (*SCOPED_EVENTS, "workflow_dispatch"):
        for flag in (*LANES, "lean-path", "wax-full-text"):
            if routes.get(flag) not in ("true", "false"):
                failures.append(f"missing or invalid route for {flag}")
    else:
        failures.append(f"unsupported event {event}")

    expectations = dict.fromkeys(("changes", "helpers", *LANES, "result", "time-budget"), "required")
    if event in SCOPED_EVENTS:
        for name in LANES:
            if routes.get(name) == "false":
                expectations[name] = "out of scope"
    if event == "workflow_dispatch" and seed:
        expectations["time-budget"] = "manual seed exemption"

    rows = []
    for name in dict.fromkeys([*expectations, *needs]):
        expectation = expectations.get(name, "required")
        result = needs.get(name, {}).get("result", "missing")
        rows.append((name, expectation, result))
        if result != "success" and (result != "skipped" or expectation == "required"):
            failures.append(f"{name}: {result} ({expectation})")
    return rows, failures


def main():
    rows, failures = verdict(
        json.loads(os.environ["NEEDS_JSON"]),
        os.environ["GITHUB_EVENT_NAME"],
        seed=os.environ["SEED"] == "true",
    )
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
        print("## ci-green", file=summary)
        print("\n| Job | Expected coverage | Result |\n| --- | --- | --- |", file=summary)
        for name, expectation, result in rows:
            print(f"| `{name}` | {expectation} | {result} |", file=summary)
        if failures:
            print("\nVerdict: **failed**\n", file=summary)
            for failure in failures:
                print(f"- {failure}", file=summary)
                print(f"::error::{failure}")
        else:
            print("\nVerdict: **passed**", file=summary)
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
