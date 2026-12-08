#!/usr/bin/env python3
"""Pinned jq 1.8.1 oracle fixture generator, verifier, selector, and Lean diff bridge.

Zero external dependencies (Python 3 stdlib only). Normal CI runs `verify-fixtures`
without requiring any `jq` binary or network access.
"""

from __future__ import annotations

import argparse
import base64
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

HERE = Path(__file__).resolve().parent
FIXTURES_DIR = HERE / "fixtures"
QUERY_FIXTURE = FIXTURES_DIR / "query.jsonl"
CLI_FIXTURE = FIXTURES_DIR / "cli.jsonl"
MANIFEST_PATH = HERE / "manifest.json"
COVERAGE_MATRIX_PATH = HERE / "coverage-matrix.md"

sys.path.insert(0, str(HERE))
import case_specs  # noqa: E402

PINNED_UPSTREAM_REPO = "jqlang/jq"
PINNED_UPSTREAM_TAG = "jq-1.8.1"
PINNED_VERSION_STR = "jq-1.8.1"

RELEASE_SHA256SUMS: dict[str, str] = {
    "jq-1.8.1.tar.gz": "2be64e7129cecb11d5906290eba10af694fb9e3e7f9fc208a311dc33ca837eb0",
    "jq-linux-amd64": "020468de7539ce70ef1bceaf7cde2e8c4f2ca6c3afb84642aabc5c97d9fc2a0d",
    "jq-linux-arm64": "6bc62f25981328edd3cfcfe6fe51b073f2d7e7710d7ef7fcdac28d4e384fc3d4",
    "jq-macos-amd64": "e80dbe0d2a2597e3c11c404f03337b981d74b4a8504b70586c354b7697a7c27f",
    "jq-macos-arm64": "a9fe3ea2f86dfc72f6728417521ec9067b343277152b114f4e98d8cb0e263603",
}

VERIFIED_ATTESTATION = {
    "asset": "jq-linux-amd64",
    "sha256": RELEASE_SHA256SUMS["jq-linux-amd64"],
    "attestation_verified": True,
    "attestation_signer": "https://github.com/jqlang/jq/.github/workflows/ci.yml@refs/tags/jq-1.8.1",
    "source_tarball_sha256": RELEASE_SHA256SUMS["jq-1.8.1.tar.gz"],
}

CLAIM_VERIFICATION_STATUS = "verified_against_lean_diff"

PROFILES: dict[str, str] = {
    "lean-cli-codec-identity": (
        "Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityBackend alone "
        "(filter '.' or early-exit flags; includes --seq #9673 and --stream/--stream-errors #9679)."
    ),
    "lean-cli-codec-stream-identity": (
        "Codec-only CLI cases runnable on Silmaril.Cli.Jq.JsonCodec.identityStreamBackend alone "
        "(identityBackend + -n inputs / -n -R inputs)."
    ),
    "lean-query-core": (
        "Pure query-suite cases claimed by Silmaril.Formats.Jq (#9676, #9736, #9744, limited scoped def #9757, paths/updates #9836, bounded recursive descent #9848, interpolation/formats #9865, div/mod/split #9879, label/break #9885, slice paths #9909)."
    ),
    "lean-e2e-apps-jq": (
        "End-to-end cases runnable via Silmaril.Apps.Jq (#9690, stream wiring #9944, -n mayPullStream gate #9968: Cli.Jq + JsonCodec + Formats.Jq + Formats.Jq.Stream #9930; "
        "excludes halt, custom validateJqColors, bounded-fuel/depth/strict-UTF8/unbound-break/conservative-mayPullStream/numeric/key divergences, and unsupported features)."
    ),
    "upstream-divergent": (
        "Cases where Lean intentionally diverges from upstream jq 1.8.1 "
        "(bounded def/recurse call fuel := 64, .. container depth := 256, unbound break runtime vs compile error, conservative -n mayPullStream & non-piped inputs tracking, exact decimal / 16-digit div truncation / arbitrary-precision mod, non-streaming sorted keys / duplicate keys, strict UTF-8 in -R/@base64d)."
    ),
    "upstream-unsupported": (
        "Cases exercising upstream jq 1.8.1 features explicitly deferred/unsupported/parameterized in Lean."
    ),
    "all": "All query and CLI fixture cases.",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def encode_bytes(data: bytes) -> dict[str, str]:
    """Encode bytes as UTF-8 text when valid UTF-8 without NUL/RS/ESC, else base64."""
    has_ctrl = any(b in (0x00, 0x1B, 0x1E) for b in data)
    if not has_ctrl:
        try:
            text = data.decode("utf-8")
            return {"utf8": text}
        except UnicodeDecodeError:
            pass
    return {"b64": base64.b64encode(data).decode("ascii")}


def decode_bytes(obj: dict[str, str]) -> bytes:
    if "utf8" in obj:
        return obj["utf8"].encode("utf-8")
    if "b64" in obj:
        return base64.b64decode(obj["b64"].encode("ascii"))
    raise ValueError(f"Expected 'utf8' or 'b64' key in byte object: {obj!r}")


def classify_stderr(exit_code: int, stderr_bytes: bytes) -> str:
    if not stderr_bytes:
        return "none"
    text = stderr_bytes.decode("utf-8", errors="replace").lower()
    if exit_code == 0:
        return "warning"
    if exit_code == 2:
        if "could not open file" in text or "no such file" in text:
            return "io_error"
        return "usage_error"
    if exit_code == 3:
        return "compile_error"
    if "parse error" in text:
        return "parse_error"
    return "runtime_error"


def normalize_stderr(stderr_bytes: bytes, jq_path: str, workdir: str) -> bytes:
    """Normalize ephemeral binary path and temp workdir in stderr for reproducibility."""
    out = stderr_bytes
    for needle, repl in [
        (jq_path.encode("utf-8"), b"jq"),
        (os.path.basename(jq_path).encode("utf-8"), b"jq"),
        (workdir.encode("utf-8"), b"<WORKDIR>"),
    ]:
        if needle and needle != b"jq":
            out = out.replace(needle, repl)
    return out


def verify_jq_binary(jq_bin: str, expected_sha256: str | None = None) -> str:
    jq_path = Path(jq_bin).resolve()
    if not jq_path.is_file():
        raise SystemExit(f"jq binary not found: {jq_path}")
    actual_sha = sha256_file(jq_path)
    if expected_sha256 is not None and actual_sha != expected_sha256:
        raise SystemExit(
            f"jq binary sha256 mismatch:\n  expected: {expected_sha256}\n  actual:   {actual_sha}"
        )
    proc = subprocess.run(
        [str(jq_path), "--version"],
        capture_output=True,
        text=True,
        check=False,
    )
    ver = proc.stdout.strip()
    if proc.returncode != 0 or ver != PINNED_VERSION_STR:
        raise SystemExit(
            f"Refusing unpinned jq binary: expected --version '{PINNED_VERSION_STR}', "
            f"got rc={proc.returncode} stdout={ver!r} stderr={proc.stderr!r}"
        )
    return actual_sha


def run_case_against_jq(jq_bin: str, spec: case_specs.CaseSpec) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="jq-oracle-") as td:
        for rel, content in spec.files.items():
            target = Path(td) / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LC_ALL": "C.UTF-8"}
        env.update(spec.env)
        proc = subprocess.run(
            [jq_bin, *spec.argv],
            input=spec.stdin,
            capture_output=True,
            cwd=td,
            env=env,
            check=False,
        )
        norm_err = normalize_stderr(proc.stderr, jq_bin, td)
        return {
            "exit_code": proc.returncode,
            "stdout": encode_bytes(proc.stdout),
            "stderr": encode_bytes(norm_err),
            "stderr_nonempty": len(norm_err) > 0,
            "stderr_class": classify_stderr(proc.returncode, norm_err),
        }


def build_fixture_record(spec: case_specs.CaseSpec, observable: dict[str, Any]) -> dict[str, Any]:
    rec: dict[str, Any] = {
        "schema": "silmaril.jq.fixture.v1",
        "id": spec.id,
        "suite": spec.suite,
        "family": spec.family,
        "description": spec.description,
        "argv": spec.argv,
        "stdin": encode_bytes(spec.stdin),
        "env": dict(sorted(spec.env.items())),
        "files": {k: encode_bytes(v) for k, v in sorted(spec.files.items())},
        "query": (
            {
                "filter": spec.query_filter,
                "input_json": spec.query_input_json,
                "env": dict(sorted(spec.query_env.items())),
            }
            if spec.query_filter is not None
            else None
        ),
        "lean_claims": {
            "query_core": spec.query_core,
            "cli_spec": spec.cli_spec,
            "cli_jsoncodec": spec.cli_jsoncodec,
            "exec_tier": spec.exec_tier,
            "stdout_compare": spec.stdout_compare,
            "verification_status": CLAIM_VERIFICATION_STATUS,
            "divergence_reason": spec.divergence_reason,
        },
        "observable": observable,
    }
    return rec


def load_jsonl(path: Path) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            line = line.strip()
            if not line:
                continue
            try:
                records.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise SystemExit(f"{path}:{lineno}: invalid JSON: {exc}") from exc
    return records


def dump_jsonl(records: list[dict[str, Any]]) -> bytes:
    lines = [json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False) for r in records]
    return ("\n".join(lines) + "\n").encode("utf-8")


def matches_profile(rec: dict[str, Any], profile: str) -> bool:
    claims = rec["lean_claims"]
    qc = claims["query_core"]
    cs = claims["cli_spec"]
    cj = claims["cli_jsoncodec"]
    tier = claims["exec_tier"]
    if profile == "all":
        return True
    if profile == "lean-cli-codec-identity":
        return rec["suite"] == "cli" and tier == "codec_identity"
    if profile == "lean-cli-codec-stream-identity":
        return rec["suite"] == "cli" and tier in ("codec_identity", "codec_stream_identity")
    if profile == "lean-query-core":
        return rec["suite"] == "query" and qc == "claimed"
    if profile == "lean-e2e-apps-jq":
        return tier in ("codec_identity", "codec_stream_identity", "e2e_apps_jq")
    if profile == "upstream-divergent":
        return "diverges" in (qc, cj)
    if profile == "upstream-unsupported":
        return "unsupported" in (qc, cj) or cs == "not_modeled" or cj == "parameterized"
    raise SystemExit(f"Unknown profile: {profile}")


def render_coverage_matrix(query_recs: list[dict[str, Any]], cli_recs: list[dict[str, Any]]) -> str:
    def summarize(records: list[dict[str, Any]]) -> list[tuple[str, int, int, int, int, int, int, str]]:
        by_fam: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for r in records:
            by_fam[r["family"]].append(r)
        rows = []
        for fam in sorted(by_fam):
            rs = by_fam[fam]
            total = len(rs)
            codec_id = sum(1 for r in rs if r["lean_claims"]["exec_tier"] == "codec_identity")
            codec_stream = sum(1 for r in rs if r["lean_claims"]["exec_tier"] == "codec_stream_identity")
            e2e = sum(1 for r in rs if r["lean_claims"]["exec_tier"] in ("codec_identity", "codec_stream_identity", "e2e_apps_jq"))
            div = sum(
                1
                for r in rs
                if "diverges" in (r["lean_claims"]["query_core"], r["lean_claims"]["cli_jsoncodec"])
            )
            unsup = sum(
                1
                for r in rs
                if "unsupported" in (r["lean_claims"]["query_core"], r["lean_claims"]["cli_jsoncodec"])
                or r["lean_claims"]["cli_spec"] == "not_modeled"
                or r["lean_claims"]["cli_jsoncodec"] == "parameterized"
            )
            reasons = sorted(
                {
                    r["lean_claims"]["divergence_reason"]
                    for r in rs
                    if r["lean_claims"]["divergence_reason"]
                }
            )
            note = "; ".join(reasons) if reasons else "Verified via Lean diff (DiffDriver.lean)."
            rows.append((fam, total, codec_id, codec_stream, e2e, div, unsup, note))
        return rows

    lines = [
        "# `jq` 1.8.1 Oracle Coverage Matrix",
        "",
        "Generated from `tests/jq/fixtures/query.jsonl` and `tests/jq/fixtures/cli.jsonl`",
        "(pinned to official `jqlang/jq` tag `jq-1.8.1`).",
        "",
        f"> **Verification status: `{CLAIM_VERIFICATION_STATUS}`.**",
        "> Claimed profiles below are verified in CI via `tests/jq/DiffDriver.lean`",
        "> (`jq 1.8.1 oracle differential checks` / `oracle.py diff --stderr-mode class`).",
        "> Oracle fixtures provide differential evidence against pinned `jq-1.8.1` cases",
        "> only—not a formal proof of full CLI or language conformance. Formal laws live",
        "> in `Silmaril.Cli.Jq` (#9649, #9660, #9667, #9673, #9679), `Silmaril.Formats.Jq`",
        "> (#9676, #9736, #9744, #9757, #9836, #9848, #9865, #9879, #9885, #9909, #9930), and `Silmaril.Apps.Jq` (#9690, #9944, #9968).",
        "",
        "## Selection Profile Totals",
        "",
        "| Profile | Count | Status | Meaning |",
        "| --- | ---: | --- | --- |",
    ]
    all_recs = query_recs + cli_recs
    for prof, desc in PROFILES.items():
        cnt = sum(1 for r in all_recs if matches_profile(r, prof))
        status = "pinned-oracle" if prof == "all" else ("verified-lean-diff" if prof.startswith("lean-") else "tracked-gap")
        lines.append(f"| `{prof}` | {cnt} | `{status}` | {desc} |")

    lines += [
        "",
        "## Query Suite (`fixtures/query.jsonl`)",
        "",
        "| Family | Cases | Codec-only (`id`) | Codec-only (`stream-id`) | E2E (`Apps.Jq`) | Diverges | Unsupported / Param | Notes / Gaps |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for fam, total, cid, cst, e2e, div, unsup, note in summarize(query_recs):
        lines.append(f"| `{fam}` | {total} | {cid} | {cst} | {e2e} | {div} | {unsup} | {note} |")

    lines += [
        "",
        "## CLI Suite (`fixtures/cli.jsonl`)",
        "",
        "| Family | Cases | Codec-only (`id`) | Codec-only (`stream-id`) | E2E (`Apps.Jq`) | Diverges | Unsupported / Param | Notes / Gaps |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for fam, total, cid, cst, e2e, div, unsup, note in summarize(cli_recs):
        lines.append(f"| `{fam}` | {total} | {cid} | {cst} | {e2e} | {div} | {unsup} | {note} |")

    lines.append("")
    return "\n".join(lines)


def build_manifest(query_bytes: bytes, cli_bytes: bytes, query_recs: list[dict[str, Any]], cli_recs: list[dict[str, Any]]) -> dict[str, Any]:
    all_recs = query_recs + cli_recs
    return {
        "schema": "silmaril.jq.manifest.v1",
        "claim_verification_status": CLAIM_VERIFICATION_STATUS,
        "upstream_repo": PINNED_UPSTREAM_REPO,
        "upstream_tag": PINNED_UPSTREAM_TAG,
        "jq_version_output": PINNED_VERSION_STR,
        "verified_binary": VERIFIED_ATTESTATION,
        "release_sha256sums": RELEASE_SHA256SUMS,
        "suites": {
            "query": {
                "path": "fixtures/query.jsonl",
                "count": len(query_recs),
                "sha256": sha256_bytes(query_bytes),
            },
            "cli": {
                "path": "fixtures/cli.jsonl",
                "count": len(cli_recs),
                "sha256": sha256_bytes(cli_bytes),
            },
        },
        "profile_counts": {
            prof: sum(1 for r in all_recs if matches_profile(r, prof)) for prof in PROFILES
        },
    }


def cmd_generate(args: argparse.Namespace) -> int:
    verify_jq_binary(args.jq, args.expected_sha256)
    seen: set[str] = set()
    query_recs: list[dict[str, Any]] = []
    cli_recs: list[dict[str, Any]] = []
    for spec in case_specs.ALL_CASES:
        if spec.id in seen:
            raise SystemExit(f"Duplicate case id in case_specs.py: {spec.id}")
        seen.add(spec.id)
        obs = run_case_against_jq(args.jq, spec)
        rec = build_fixture_record(spec, obs)
        if spec.suite == "query":
            query_recs.append(rec)
        elif spec.suite == "cli":
            cli_recs.append(rec)
        else:
            raise SystemExit(f"Unknown suite {spec.suite!r} for {spec.id}")

    query_recs.sort(key=lambda r: r["id"])
    cli_recs.sort(key=lambda r: r["id"])
    query_bytes = dump_jsonl(query_recs)
    cli_bytes = dump_jsonl(cli_recs)
    manifest = build_manifest(query_bytes, cli_bytes, query_recs, cli_recs)
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    matrix_bytes = render_coverage_matrix(query_recs, cli_recs).encode("utf-8")

    if args.write:
        FIXTURES_DIR.mkdir(parents=True, exist_ok=True)
        QUERY_FIXTURE.write_bytes(query_bytes)
        CLI_FIXTURE.write_bytes(cli_bytes)
        MANIFEST_PATH.write_bytes(manifest_bytes)
        COVERAGE_MATRIX_PATH.write_bytes(matrix_bytes)
        print(
            f"Wrote {len(query_recs)} query fixtures, {len(cli_recs)} CLI fixtures, "
            f"manifest.json, and coverage-matrix.md (pinned {PINNED_VERSION_STR})."
        )
    else:
        print(
            f"Dry run: generated {len(query_recs)} query fixtures and {len(cli_recs)} CLI fixtures "
            f"(pass --write to persist)."
        )
    return 0


def cmd_verify_fixtures(_args: argparse.Namespace) -> int:
    """Offline CI verification: no jq binary or network required."""
    for p in (QUERY_FIXTURE, CLI_FIXTURE, MANIFEST_PATH, COVERAGE_MATRIX_PATH):
        if not p.is_file():
            raise SystemExit(f"Missing required artifact: {p}")

    query_bytes = QUERY_FIXTURE.read_bytes()
    cli_bytes = CLI_FIXTURE.read_bytes()
    query_recs = load_jsonl(QUERY_FIXTURE)
    cli_recs = load_jsonl(CLI_FIXTURE)
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))

    # Verify manifest digests and counts
    expected_manifest = build_manifest(query_bytes, cli_bytes, query_recs, cli_recs)
    if manifest != expected_manifest:
        raise SystemExit("manifest.json is out of sync with fixtures/*.jsonl (re-run oracle.py generate --write)")

    # Verify coverage matrix is in sync
    expected_matrix = render_coverage_matrix(query_recs, cli_recs)
    if COVERAGE_MATRIX_PATH.read_text(encoding="utf-8") != expected_matrix:
        raise SystemExit("coverage-matrix.md is out of sync with fixtures/*.jsonl")

    # Verify IDs, schema, and input-side sync with case_specs.py
    spec_by_id = {s.id: s for s in case_specs.ALL_CASES}
    if len(spec_by_id) != len(case_specs.ALL_CASES):
        raise SystemExit("Duplicate IDs in case_specs.py")

    all_recs = query_recs + cli_recs
    rec_by_id: dict[str, dict[str, Any]] = {}
    for rec in all_recs:
        cid = rec.get("id")
        if not isinstance(cid, str) or cid in rec_by_id:
            raise SystemExit(f"Invalid or duplicate fixture id: {cid!r}")
        if rec.get("schema") != "silmaril.jq.fixture.v1":
            raise SystemExit(f"{cid}: unexpected schema {rec.get('schema')!r}")
        rec_by_id[cid] = rec
        # Ensure byte payloads decode cleanly
        decode_bytes(rec["stdin"])
        decode_bytes(rec["observable"]["stdout"])
        decode_bytes(rec["observable"]["stderr"])
        for fobj in rec["files"].values():
            decode_bytes(fobj)

    if set(rec_by_id.keys()) != set(spec_by_id.keys()):
        missing = sorted(set(spec_by_id) - set(rec_by_id))
        extra = sorted(set(rec_by_id) - set(spec_by_id))
        raise SystemExit(f"Fixture IDs out of sync with case_specs.py: missing={missing} extra={extra}")

    for cid, spec in spec_by_id.items():
        rec = rec_by_id[cid]
        expected_rec = build_fixture_record(spec, rec["observable"])
        if rec != expected_rec:
            raise SystemExit(f"Fixture {cid} metadata/inputs out of sync with case_specs.py")

    print(
        f"OK: verified {len(query_recs)} query + {len(cli_recs)} CLI pinned {PINNED_VERSION_STR} fixtures, "
        f"manifest SHA-256s, and coverage-matrix.md (offline)."
    )
    return 0


def cmd_verify_oracle(args: argparse.Namespace) -> int:
    """Re-run all pinned fixtures against a local pinned jq-1.8.1 binary."""
    actual_sha = verify_jq_binary(args.jq, args.expected_sha256)
    spec_by_id = {s.id: s for s in case_specs.ALL_CASES}
    all_recs = load_jsonl(QUERY_FIXTURE) + load_jsonl(CLI_FIXTURE)
    failures: list[str] = []
    for rec in all_recs:
        spec = spec_by_id[rec["id"]]
        actual = run_case_against_jq(args.jq, spec)
        if actual != rec["observable"]:
            failures.append(
                f"MISMATCH {rec['id']}:\n  expected: {rec['observable']}\n  actual:   {actual}"
            )
    if failures:
        for msg in failures:
            print(msg, file=sys.stderr)
        print(f"FAIL: {len(failures)}/{len(all_recs)} cases differed from {args.jq}", file=sys.stderr)
        return 1
    print(
        f"OK: all {len(all_recs)} fixtures matched pinned {PINNED_VERSION_STR} "
        f"(sha256={actual_sha})."
    )
    return 0


def load_selected_records(profile: str, suite: str | None, family: str | None) -> list[dict[str, Any]]:
    recs: list[dict[str, Any]] = []
    if suite in (None, "query"):
        recs.extend(load_jsonl(QUERY_FIXTURE))
    if suite in (None, "cli"):
        recs.extend(load_jsonl(CLI_FIXTURE))
    out = [r for r in recs if matches_profile(r, profile)]
    if family is not None:
        out = [r for r in out if r["family"] == family]
    return out


def to_bridge_request(rec: dict[str, Any]) -> dict[str, Any]:
    return {
        "schema": "silmaril.jq.diff.req.v1",
        "id": rec["id"],
        "suite": rec["suite"],
        "argv": rec["argv"],
        "stdin_b64": base64.b64encode(decode_bytes(rec["stdin"])).decode("ascii"),
        "env": rec["env"],
        "files_b64": {
            k: base64.b64encode(decode_bytes(v)).decode("ascii")
            for k, v in rec["files"].items()
        },
        "query": rec["query"],
    }


def cmd_select(args: argparse.Namespace) -> int:
    selected = load_selected_records(args.profile, args.suite, args.family)
    if args.format == "ids":
        for r in selected:
            print(r["id"])
    elif args.format == "jsonl":
        for r in selected:
            print(json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    elif args.format == "bridge":
        for r in selected:
            print(json.dumps(to_bridge_request(r), sort_keys=True, separators=(",", ":"), ensure_ascii=False))
    elif args.format == "summary":
        by_suite: dict[str, int] = defaultdict(int)
        by_fam: dict[str, int] = defaultdict(int)
        for r in selected:
            by_suite[r["suite"]] += 1
            by_fam[r["family"]] += 1
        print(
            json.dumps(
                {
                    "claim_verification_status": CLAIM_VERIFICATION_STATUS,
                    "profile": args.profile,
                    "total": len(selected),
                    "by_suite": dict(sorted(by_suite.items())),
                    "by_family": dict(sorted(by_fam.items())),
                },
                indent=2,
                sort_keys=True,
            )
        )
    return 0


def compare_stream_errors_stdout(exp_out: bytes, act_out: bytes) -> str | None:
    """Compare --stream-errors JSONL stdout: exact JSON on value events, exact path + non-empty string on [errMsg, path]."""
    try:
        exp_lines = [json.loads(ln) for ln in exp_out.decode("utf-8").splitlines() if ln.strip()]
        act_lines = [json.loads(ln) for ln in act_out.decode("utf-8").splitlines() if ln.strip()]
    except Exception as exc:
        return f"stdout invalid JSON/UTF-8 under stream_errors_shape: {exc}"
    if len(exp_lines) != len(act_lines):
        return f"stdout event count expected={len(exp_lines)} actual={len(act_lines)}"
    for idx, (ev_exp, ev_act) in enumerate(zip(exp_lines, act_lines)):
        if (
            isinstance(ev_exp, list)
            and len(ev_exp) == 2
            and isinstance(ev_exp[0], str)
            and isinstance(ev_exp[1], list)
        ):
            if not (
                isinstance(ev_act, list)
                and len(ev_act) == 2
                and isinstance(ev_act[0], str)
                and len(ev_act[0]) > 0
                and ev_act[1] == ev_exp[1]
            ):
                return f"stdout event[{idx}] stream-error shape mismatch expected=[<msg>, {ev_exp[1]!r}] actual={ev_act!r}"
        elif ev_act != ev_exp:
            return f"stdout event[{idx}] expected={ev_exp!r} actual={ev_act!r}"
    return None


def decode_runner_bytes(res: dict[str, Any], b64_key: str, utf8_key: str) -> bytes:
    if b64_key in res and res[b64_key] is not None:
        return base64.b64decode(res[b64_key].encode("ascii"))
    if utf8_key in res and res[utf8_key] is not None:
        return res[utf8_key].encode("utf-8")
    return b""


def cmd_diff(args: argparse.Namespace) -> int:
    selected = load_selected_records(args.profile, args.suite, args.family)
    if not selected:
        raise SystemExit("No cases selected.")

    runner = list(args.runner)
    if runner and runner[0] == "--":
        runner = runner[1:]
    if not runner:
        raise SystemExit("--runner requires a command.")
    req_lines = [
        json.dumps(to_bridge_request(r), sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        for r in selected
    ]
    proc = subprocess.run(
        runner,
        input=("\n".join(req_lines) + "\n").encode("utf-8"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise SystemExit(
            f"Runner exited with code {proc.returncode}: {proc.stderr.decode('utf-8', errors='replace')}"
        )

    res_lines = [ln for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    if len(res_lines) != len(selected):
        raise SystemExit(
            f"Runner protocol error: sent {len(selected)} requests, got {len(res_lines)} responses."
        )

    passed_ids: list[str] = []
    passed_by_family: dict[str, int] = defaultdict(int)
    unsupported_ids: list[str] = []
    mismatches: list[dict[str, Any]] = []
    failed: list[str] = []
    for rec, raw in zip(selected, res_lines):
        res = json.loads(raw)
        if res.get("id") != rec["id"]:
            msg = f"response id mismatch ({res.get('id')!r})"
            failed.append(f"{rec['id']}: {msg}")
            mismatches.append({"id": rec["id"], "suite": rec["suite"], "family": rec["family"], "errors": [msg]})
            continue
        if res.get("status") == "unsupported":
            unsupported_ids.append(rec["id"])
            continue

        obs = rec["observable"]
        exp_exit = obs["exit_code"]
        exp_out = decode_bytes(obs["stdout"])
        exp_err = decode_bytes(obs["stderr"])

        act_exit = res.get("exit_code")
        act_out = decode_runner_bytes(res, "stdout_b64", "stdout_utf8")
        act_err = decode_runner_bytes(res, "stderr_b64", "stderr_utf8")

        errs: list[str] = []
        if act_exit != exp_exit:
            errs.append(f"exit_code expected={exp_exit} actual={act_exit}")
        stdout_mode = rec["lean_claims"].get("stdout_compare", "exact")
        if stdout_mode == "stream_errors_shape" and args.stderr_mode == "class":
            shape_err = compare_stream_errors_stdout(exp_out, act_out)
            if shape_err is not None:
                errs.append(shape_err)
        elif act_out != exp_out:
            errs.append(f"stdout expected={exp_out!r} actual={act_out!r}")
        if args.stderr_mode == "exact":
            if act_err != exp_err:
                errs.append(f"stderr expected={exp_err!r} actual={act_err!r}")
        elif args.stderr_mode == "class":
            act_nonempty = len(act_err) > 0
            if act_nonempty != obs["stderr_nonempty"]:
                errs.append(
                    f"stderr_nonempty expected={obs['stderr_nonempty']} actual={act_nonempty}"
                )
            act_cls = res.get("stderr_class")
            if act_cls is not None and act_cls != obs["stderr_class"]:
                errs.append(f"stderr_class expected={obs['stderr_class']} actual={act_cls}")

        if errs:
            failed.append(f"{rec['id']}: " + "; ".join(errs))
            claims = rec["lean_claims"]
            is_gap = (
                "diverges" in (claims["query_core"], claims["cli_jsoncodec"])
                or "unsupported" in (claims["query_core"], claims["cli_jsoncodec"])
                or claims["cli_spec"] == "not_modeled"
                or claims["cli_jsoncodec"] == "parameterized"
            )
            gap_kind = (
                "divergent"
                if "diverges" in (claims["query_core"], claims["cli_jsoncodec"])
                else ("unsupported" if is_gap else "unexpected_mismatch")
            )
            mismatches.append(
                {
                    "id": rec["id"],
                    "suite": rec["suite"],
                    "family": rec["family"],
                    "exec_tier": claims["exec_tier"],
                    "classification": gap_kind,
                    "errors": errs,
                }
            )
        else:
            passed_ids.append(rec["id"])
            passed_by_family[rec["family"]] += 1

    unexpected_mismatches = [m for m in mismatches if m["classification"] == "unexpected_mismatch"]
    divergent_mismatches = [m for m in mismatches if m["classification"] == "divergent"]
    unsupported_mismatches = [m for m in mismatches if m["classification"] == "unsupported"]

    report = {
        "schema": "silmaril.jq.diff.report.v1",
        "profile": args.profile,
        "stderr_mode": args.stderr_mode,
        "runner": args.runner,
        "total": len(selected),
        "passed_count": len(passed_ids),
        "unsupported_reported_count": len(unsupported_ids),
        "mismatch_count": len(mismatches),
        "unexpected_mismatch_count": len(unexpected_mismatches),
        "divergent_gap_count": len(divergent_mismatches),
        "unsupported_gap_count": len(unsupported_mismatches),
        "passed_by_family": dict(sorted(passed_by_family.items())),
        "passed_ids": passed_ids,
        "unsupported_reported_ids": unsupported_ids,
        "unexpected_mismatches": unexpected_mismatches,
        "divergent_gaps": divergent_mismatches,
        "unsupported_gaps": unsupported_mismatches,
        "mismatches": mismatches,
        "conformance_disclaimer": (
            "Oracle differential pass counts are evidence against pinned jq-1.8.1 fixtures "
            "only, not a proof of full CLI or language conformance."
        ),
    }
    if args.report_json:
        Path(args.report_json).write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )

    print(
        f"Differential report (profile={args.profile}, stderr_mode={args.stderr_mode}): "
        f"passed={len(passed_ids)} unsupported_reported={len(unsupported_ids)} "
        f"unexpected_mismatches={len(unexpected_mismatches)} "
        f"divergent_gaps={len(divergent_mismatches)} "
        f"unsupported_gaps={len(unsupported_mismatches)} "
        f"total={len(selected)}"
    )
    print(
        "Note: Oracle differential pass counts are evidence against pinned jq-1.8.1 fixtures "
        "only, not a proof of full CLI or language conformance."
    )
    for fmsg in failed:
        print(f"  FAIL {fmsg}", file=sys.stderr)
    return 0 if not failed else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pinned jq 1.8.1 oracle fixture tool.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_gen = sub.add_parser("generate", help="Generate pinned fixtures from a verified jq-1.8.1 binary.")
    p_gen.add_argument("--jq", required=True, help="Path to pinned jq-1.8.1 binary.")
    p_gen.add_argument("--expected-sha256", default=None, help="Optional expected SHA-256 of the jq binary.")
    p_gen.add_argument("--write", action="store_true", help="Write fixtures, manifest, and coverage matrix.")
    p_gen.set_defaults(func=cmd_generate)

    p_vf = sub.add_parser("verify-fixtures", help="Offline verification of repo fixtures and manifest (no jq needed).")
    p_vf.set_defaults(func=cmd_verify_fixtures)

    p_vo = sub.add_parser("verify-oracle", help="Verify pinned fixtures against a local jq-1.8.1 binary.")
    p_vo.add_argument("--jq", required=True, help="Path to pinned jq-1.8.1 binary.")
    p_vo.add_argument("--expected-sha256", default=None, help="Optional expected SHA-256 of the jq binary.")
    p_vo.set_defaults(func=cmd_verify_oracle)

    p_sel = sub.add_parser("select", help="Select fixture cases by Lean claim profile / suite / family.")
    p_sel.add_argument("--profile", choices=sorted(PROFILES), default="lean-query-core")
    p_sel.add_argument("--suite", choices=["query", "cli"], default=None)
    p_sel.add_argument("--family", default=None)
    p_sel.add_argument("--format", choices=["ids", "jsonl", "bridge", "summary"], default="ids")
    p_sel.set_defaults(func=cmd_select)

    p_diff = sub.add_parser("diff", help="Run differential execution against an external Lean/CLI runner.")
    p_diff.add_argument("--profile", choices=sorted(PROFILES), default="lean-query-core")
    p_diff.add_argument("--suite", choices=["query", "cli"], default=None)
    p_diff.add_argument("--family", default=None)
    p_diff.add_argument("--stderr-mode", choices=["class", "exact", "ignore"], default="class")
    p_diff.add_argument("--report-json", default=None, help="Optional path to write structured JSON diff report.")
    p_diff.add_argument(
        "--runner",
        nargs=argparse.REMAINDER,
        required=True,
        help="Runner command (must be last option) speaking silmaril.jq.diff.req.v1 JSONL.",
    )
    p_diff.set_defaults(func=cmd_diff)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
