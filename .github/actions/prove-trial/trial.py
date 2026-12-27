"""Run a fresh staging check. Never execute a file from the submitted tree."""

import json
import os
from pathlib import Path
from time import monotonic

from covalence.cas import decode_typed
from covalence.checker import Verdict
from hiloop_common.credentials import API_URLS, Env
from hiloop_common.prove.auth import check_api
from hiloop_common.prove.directory import Artifact, Control, git_commit, verified_receipt
from hiloop_common.prove.records import DEFAULT_LIMITS, Budget
from hiloop_common.prove.release import Promotion, Release
from hiloop_common.prove.seed import promote
from hiloop_common.silmaril import recipe
from hiloop_common.silmaril.client import check_cached_suite, check_project
from hiloop_common.silmaril.policy import Evidence, Plan, Project, Silmaril, commit_header

REPO_ID = "1433435622"
SPACE = f"prove-staging-{REPO_ID}"
SOURCE = Path("source")


def project(env, event, repo):
    operation = env["OPERATION"]
    name = env["GITHUB_EVENT_NAME"]
    head = env["COMMIT"]
    if (
        env["GITHUB_REPOSITORY_ID"] != REPO_ID
        or env["GITHUB_REPOSITORY"] != Silmaril.public
        or operation not in ("suite", "pages", "record")
        or (operation != "record" and head != env["GITHUB_SHA"])
    ):
        raise ValueError("unexpected repository, operation or head")

    flags = {}
    if name == "pull_request":
        pr = event["pull_request"]
        if (
            operation != "suite"
            or env["GITHUB_REF"] != f"refs/pull/{pr['number']}/merge"
            or str(pr["head"]["repo"]["id"]) != REPO_ID
        ):
            raise ValueError("expected a same-repository pull request merge")
        _, parents = commit_header(git_commit(repo, head, DEFAULT_LIMITS))
        if parents != [pr["base"]["sha"], pr["head"]["sha"]]:
            raise ValueError("merge parents disagree with the event")
        lane = "pr"
        flags = dict(pr=pr["number"], base=parents[0], against_main=pr["base"]["ref"] == "main")
    else:
        if env["GITHUB_REF"] != "refs/heads/main":
            raise ValueError("expected main")
        lane = {"push": "main", "workflow_dispatch": "dispatch", "schedule": "nightly"}[name]
        if operation == "record":
            if name != "workflow_dispatch" or not env["CHECKED_RUN"]:
                raise ValueError("publication requires a dispatch for a checked push")
            lane = "record"
        elif operation == "pages" and lane == "nightly":
            raise ValueError("unexpected Pages schedule")

    return Project(
        repository_id=REPO_ID,
        head=head,
        lane=lane,
        pages=operation == "pages",
        fresh=f"{env['GITHUB_RUN_ID']}-{env['GITHUB_RUN_ATTEMPT']}",
        **flags,
    )


def resident(work):
    return work.lane in ("pr", "dispatch") and not work.pages


def collect(http, release, work, state, checked_run, out):
    run, result = verified_receipt(state)
    print(f"{result.verdict} check {state.request} run {state.run_cid}")
    out.mkdir()
    (out / "receipt.json").write_text(state.model_dump_json())
    if run.log:
        Artifact(http, state, [run.log]).download(out / "check.log", max_bytes=Budget.log_bytes)
    if timing := run.artifacts.get("timings"):
        evidence = decode_typed(timing, Artifact(http, state, [timing]).read(), Evidence)
        (out / "timings.json").write_text(evidence.model_dump_json())
    if wasm := run.artifacts.get("wasm-checks.json"):
        Artifact(http, state, [wasm]).download(
            out / "wasm-checks.json", max_bytes=release.checker.output_bytes
        )
    if result.verdict != Verdict.PASS:
        return 1
    if resident(work):
        print(f"Resident worker {run.elapsed_ms} ms")
        if result.output is None:
            raise ValueError("missing resident plan")
        plan = decode_typed(result.output, Artifact(http, state, [result.output]).read(), Plan)
        plan.validate_for(work)
        if work.pr and (plan.proof or recipe.broad_scope(SOURCE, work.head, work.base, plan)):
            raise ValueError("expected a scoped resident plan without shortcuts")
        print(plan.summary())
        (out / "plan.json").write_text(plan.model_dump_json())
    elif work.pages:
        name = "pages-site.tar.gz"
        Artifact(http, state, [run.artifacts[name]]).download(
            out / name, max_bytes=release.checker.output_bytes
        )
    elif work.lane == "record":
        name = "lake-record.tar"
        record = run.artifacts[name]
        promotion = Promotion(
            head=work.head, checked_run=checked_run, request=state.request, run=state.run_cid
        )
        manifest = promote(http, "build", promotion)
        if (
            manifest.space != SPACE
            or manifest.repository != Silmaril.public
            or manifest.artifact != name
            or manifest.record != record
            or manifest.checker != release.checker_cid
            or manifest.image != release.image
        ):
            raise ValueError("staging ref does not match the approved build")
        (out / "build.json").write_text(manifest.model_dump_json())
        print(f"{SPACE}/build {manifest.cid}")
    return 0


def submit(http, checker, repo, work):
    if not resident(work):
        return check_project(http, checker, repo, work)
    start = monotonic()
    state = check_cached_suite(http, checker, repo, work, staging="warm")
    elapsed = round((monotonic() - start) * 1000)
    print(f"Resident client {elapsed} ms")
    return state


def main():
    release = Release.model_validate_json(Path("release.json").read_bytes())
    if "lake" not in release.dependencies:
        raise ValueError("missing Lake release")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    work = project(os.environ, event, SOURCE)
    control = Control(url=API_URLS[Env.STAGING] + "/ci", space=SPACE)
    with check_api(control) as http:
        state = submit(http, release.checker_cid, SOURCE, work)
        return collect(http, release, work, state, os.environ["CHECKED_RUN"], Path("results"))


if __name__ == "__main__":
    raise SystemExit(main())
