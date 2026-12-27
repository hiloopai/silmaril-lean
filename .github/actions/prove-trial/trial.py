"""Run a fresh staging check. Never execute a file from the submitted tree."""

from dataclasses import replace
import json
import os
from pathlib import Path
from time import monotonic

from covalence.cas import decode_typed
from covalence.checker import Verdict
from hiloop_common.credentials import API_URLS, Env
from hiloop_common.prove import client
from hiloop_common.prove.protocol import tree_blob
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
    if work.pr:
        print(f"Resident worker {run.elapsed_ms} ms")
        if result.output is None:
            raise ValueError("missing resident plan")
        plan = decode_typed(result.output, Artifact(http, state, [result.output]).read(), Plan)
        plan.validate_for(work)
        if plan.proof or recipe.broad_scope(SOURCE, work.head, work.base, plan):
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
    if not work.pr:
        return check_project(http, checker, repo, work)
    start = monotonic()
    state = check_cached_suite(http, checker, repo, work, staging="warm")
    elapsed = round((monotonic() - start) * 1000)
    print(f"Resident client {elapsed} ms")
    return state


def baseline(work):
    """Time a fresh scoped v1 submission from the same runner class as the resident trial."""
    if work.pr != 13357 or not work.against_main or not work.base or work.pages:
        raise ValueError("expected the HDD trial merge")
    # The harness itself changes the selector. Replay only the historical trial tree, not this PR tip.
    fixture = "54aebe4b2caf48eda305673bbb8e84f73cdf3746"
    client.git(SOURCE, "fetch", "-q", "--depth=2", "--no-tags",
               "https://github.com/hiloopai/silmaril-lean", fixture)
    _, parents = commit_header(git_commit(SOURCE, fixture, DEFAULT_LIMITS))
    if parents != [work.base, "9e0972592faa911bf006862720378134884cdea8"]:
        raise ValueError("unexpected historical merge")
    work = work.model_copy(update={"head": fixture})
    print(f"Baseline replay {work.head} against {work.base}")
    seed = "3253ba8407cc991e7412e486bf99e25e6d192a85"
    with client.connect(Env.STAGING) as api:
        start = monotonic()
        base = client.base_tree(SOURCE, work.base)
        head = client.base_tree(SOURCE, work.head)
        build = recipe.submission(base, head, work.head, work.repository, [work.head, work.base, seed])
        build = replace(build, sources={**build.sources, build.request.base: tree_blob(base.files)})
        opening = recipe.affinity(SOURCE, work.head, work.repository)
        session = client.Session(api, opening={**opening, "live_only": True})
        session.reopen()

        def execute(step, phase):
            opened = session.opened
            initial = client.submit_job(session, step)
            job = client.followed_in(session, initial, opened, lambda _: None)
            if (
                job.id != initial.id or not recipe.matches(step, job)
                or job.checker != ("lake-build" if phase == "build" else "run")
                or job.units != step.request.model_dump().get("units", [])
                or job.error or not job.result or job.result.verdict != "pass"
            ):
                raise ValueError(f"invalid or failed {phase}")
            print(f"{phase} {job.seconds:.3f} s")
            return job.result.outputs

        def check():
            scope = recipe.selector(SOURCE, work.head, work.base, public=True)
            plan = recipe.select_plan(session, build, scope, execute)
            plan.validate_for(work)
            if recipe.broad_scope(SOURCE, work.head, work.base, plan) or plan.targets != [
                "+Silmaril.Machine.HDD.Tests"
            ] or not plan.hdd:
                raise ValueError("expected only the scoped HDD regression and kernel replay")
            if plan.digest != "707997fde38f0b4cebc0beea19c84df8da8f51dcb7f457d8ac099d43b625a75a":
                raise ValueError("unexpected baseline plan digest")
            print(plan.summary())
            recipe.verify_plan(build, plan, execute, public=True)
            print(f"Baseline client {round((monotonic() - start) * 1000)} ms")

        client.conclude(session, check, detach=False)


def main():
    release = Release.model_validate_json(Path("release.json").read_bytes())
    if "lake" not in release.dependencies:
        raise ValueError("missing Lake release")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    work = project(os.environ, event, SOURCE)
    if os.environ.get("HDD_BASELINE") == "1":
        return baseline(work)
    control = Control(url=API_URLS[Env.STAGING] + "/ci", space=SPACE)
    with check_api(control) as http:
        state = submit(http, release.checker_cid, SOURCE, work)
        return collect(http, release, work, state, os.environ["CHECKED_RUN"], Path("results"))


if __name__ == "__main__":
    raise SystemExit(main())
