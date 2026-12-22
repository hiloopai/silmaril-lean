"""Fetch verified results without executing files from the submitted tree."""

import json
import os
from pathlib import Path

from covalence.cas import decode_typed
from covalence.checker import Verdict
from hiloop_common.credentials import API_URLS, Env
from hiloop_common.prove.auth import check_api
from hiloop_common.prove.directory import (
    Artifact,
    Control,
    git_commit,
    verified_receipt,
)
from hiloop_common.prove.records import DEFAULT_LIMITS, Budget
from hiloop_common.prove.release import Promotion, Release
from hiloop_common.prove.seed import promote
from hiloop_common.silmaril.client import check_project
from hiloop_common.silmaril.policy import Evidence, Project, Silmaril, commit_header

REPO_ID = "1433435622"


def target(environment):
    return Control(
        url=API_URLS[environment] + "/ci", space=f"prove-{environment}-{REPO_ID}"
    )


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

    wax = env["WAX"]
    if wax not in ("true", "false") or (wax == "true" and operation != "suite"):
        raise ValueError("invalid Wax selection")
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
        flags = dict(
            pr=pr["number"], base=parents[0], against_main=pr["base"]["ref"] == "main"
        )
    else:
        if env["GITHUB_REF"] != "refs/heads/main":
            raise ValueError("expected main")
        lane = {"push": "main", "workflow_dispatch": "dispatch", "schedule": "nightly"}[
            name
        ]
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
        wax=wax == "true",
        fresh=f"{env['GITHUB_RUN_ID']}-{env['GITHUB_RUN_ATTEMPT']}",
        **flags,
    )


def collect(http, release, work, state, checked_run, out, environment):
    run, result = verified_receipt(state)
    print(f"{result.verdict} check {state.request} run {state.run_cid}")
    out.mkdir()
    output = out.parent if environment == Env.PRODUCTION else out
    (out / "receipt.json").write_text(state.model_dump_json())
    if run.log:
        Artifact(http, state, [run.log]).download(
            out / "check.log", max_bytes=Budget.log_bytes
        )
    if timing := run.artifacts.get("timings"):
        evidence = decode_typed(
            timing, Artifact(http, state, [timing]).read(), Evidence
        )
        (out / "timings.json").write_text(evidence.model_dump_json())
    if wasm := run.artifacts.get("wasm-checks.json"):
        Artifact(http, state, [wasm]).download(
            output / "wasm-checks.json", max_bytes=release.checker.output_bytes
        )
    if result.verdict != Verdict.PASS:
        return 1
    if work.pages:
        name = "pages-site.tar.gz"
        Artifact(http, state, [run.artifacts[name]]).download(
            output / name, max_bytes=release.checker.output_bytes
        )
    elif work.lane == "record":
        name = "lake-record.tar"
        record = run.artifacts[name]
        promotion = Promotion(
            head=work.head,
            checked_run=checked_run,
            request=state.request,
            run=state.run_cid,
        )
        manifest = promote(http, "build", promotion)
        if (
            manifest.space != target(environment).space
            or not manifest.readers.public
            or manifest.repository != Silmaril.public
            or manifest.artifact != name
            or manifest.record != record
            or manifest.checker != release.checker_cid
            or manifest.image != release.image
        ):
            raise ValueError("ref does not match the approved public build")
        (out / "build.json").write_text(manifest.model_dump_json())
        print(f"{manifest.space}/build {manifest.cid}")
    return 0


def selected(plan):
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
        print(f"full-suite={str(plan.full).lower()}", file=stream)


def main():
    release = Release.model_validate_json(Path("release.json").read_bytes())
    if "lake" not in release.dependencies:
        raise ValueError("missing Lake release")
    repo = Path("source")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    work = project(os.environ, event, repo)
    environment = Env(os.environ["PROVE_ENV"])
    with check_api(target(environment)) as http:
        state = check_project(
            http, release.checker_cid, repo, work, on_selected=selected
        )
        return collect(
            http,
            release,
            work,
            state,
            os.environ["CHECKED_RUN"],
            Path("results"),
            environment,
        )


if __name__ == "__main__":
    raise SystemExit(main())
