# Continuous integration

`CI` is the automatic entry point. Small reusable workflows keep each check
readable. The [path filters](../.github/paths-filter.yml) select the checks; a
manual `CI` run selects all of them. Its optional `seed` input permits a cold
build; normal runs keep the automatic time limits. Draft pull requests run helper, probe and
development-environment checks, but defer the full Lean build until ready.

| Check | Work | Automatic timeout |
| --- | --- | --- |
| Lean and native | `make check` on what the diff can change, staged CLI smoke | 30 minutes on prove; 90 on main pushes and seed dispatches; 15 on fork pull requests |
| Nightly | The full `make check` on main | 15 minutes |
| LPS reality probes | Offline fixtures, 49 native probes, mutation/live tests | 5 minutes |
| Redis ARGREP probe | `make redis-argrep-check` against the digest in the Redis reference when the suite is present | 5 minutes |
| Development environments | Docker and Nix cross-tool smoke, in parallel | 10 minutes each |
| CI helpers | Cache credential/path tests and timing tests | 2 minutes |
| CI | Require every selected check to pass | 1 minute |
| CI time budget | Enforce the timing limits below after correctness checks finish | 2 minutes |
| SQLite strict replay | `checks`: Python and Git checks of the frozen ledger inputs on pull requests that touch them; `strict`: cold rebuild and kernel replay, nightly on main or by hand | 5 minutes; 75 minutes |
| Life universality cold build | [Cache-free Life proof build and audit](projects/computability/life-universality.md#checking), nightly or by hand; on manifest changes, only the retained-pin check | 150 minutes; 5 for the pin check |

`make check` builds the full Lean library and native tools with `--wfail`. It runs
the layout, process facts, header, SHA artifact, x86 catalogue and offline LPS
checks, then all 18 native release suites. These checks use one build tree.
Independent jobs run in parallel.

On main and nightly, `make check` runs in full. A pull request runs it on the Lake
targets that `make scope BASE=HEAD^1` (`cov-lake-cache scope`) chooses:
- each changed module and every module that imports it;
- a module whose `include_str` or `include_bytes` file changed;
- a library whose `needs` input changed.

The executables and the 18 release suites run when an executable's import closure
changed. These changes check everything:
- any Lake configuration or toolchain file;
- any other file that is not in the Makefile's `SCOPE_EXCLUDE` list (files that
  Lake never reads), such as `.github/`, the `Makefile` or `tools/binaryen-lean/`.
With no Lake target, the job restores nothing and runs only the source checks.

When the Redis ARGREP job is selected and the probe is present, the job covers
the probe and its two Python helpers. Lake scope can then exclude those three
files and includes `Silmaril.Servers.Redis.Data.Arrays.Grep.Checks` when present.
A full Lake build covers that module through the `Silmaril` library. The
separate probe job still runs when another file triggers the full Lake fallback.
Changes under `tests/servers/redis-data/` select Lean even when they touch
none of the three Python inputs, so an unknown input there still checks every target.

Run the ARGREP fixtures with `python3 -m unittest discover -s scripts -p
'test_ci_redis_argrep.py'`. The CI helpers run the same tests and exercise the
Make runner, the aggregate gate, and Make's interface to the scope planner.
To also exercise the real path filter and scope planner, put `cov-lake-cache`
from the [pinned Lake cache action](../.github/actions/lake-cache-tool/action.yml)
on `PATH` and run the following from the repository root with Node installed.
This uses a small Git and Lake fixture and runs without Docker or Lean builds.

```bash
scratch=$(mktemp -d)
pin=$(sed -n 's/.*uses: dorny\/paths-filter@\([0-9a-f]*\).*/\1/p' .github/workflows/ci.yml)
git -C "$scratch" init -q
git -C "$scratch" fetch -q --depth=1 https://github.com/dorny/paths-filter.git "$pin"
git -C "$scratch" checkout -q --detach FETCH_HEAD
ARGREP_PATHS_FILTER="$scratch/dist/index.js" \
  python3 -m unittest discover -s scripts -p 'test_ci_redis_argrep.py' -v
```

## SQLite strict replay

[`sqlite-replay-ledger.yml`](../.github/workflows/sqlite-replay-ledger.yml) guards the frozen
SQLite ledger, whose pinned milestone ledgers must reproduce byte for byte. Three layers check it:

1. Pull request CI (`Lean and native`) builds every Lake module the diff can change with
   `--wfail` on a warm cache, including the replay's Lean roots when the diff reaches them.
   `make check` then runs the reduced host-side SQLite checks:
   `examples/sqlite-source-spec/check.sh --lean` and `check-timeout.sh --lean`,
   `tools/sqlite-diagnostic-predicates/replay.py --lean-only`,
   `tools/sqlite-pure-leaf/check.py` on its vendored fixtures,
   `tools/sqlite-leaf-bundle/check.py` with `dasl.py --linked-only`, and
   `tools/sqlite-canonical-pure/replay.py`. None of them rebuilds SQLite.
2. The `checks` job of this workflow (under a minute of Python and Git) runs on a pull request
   that touches the ledger tool, the diagnostic receipts or the frozen baseline inputs (its
   `paths` filter). It checks that the diagnostic receipts stay compatible with the #6505
   milestone (`test_diagnostic_history.py`) and that every input in `baseline.json` is
   byte-identical to the audit revision (`test_baseline.py`). It builds neither Docker nor Lean.
3. The `strict` job runs the full cold multi-compiler audit nightly on main at 06:43 UTC
   (`43 6 * * *`) and by hand on any branch, never on pull requests. In the pinned Debian image
   it rebuilds the SQLite ELF matrix and the ET_REL `sqlite3.o` objects with GCC and Clang and
   regenerates the Lean source specifications from Clang's AST. It runs what `make check` does
   not: the full `sqlite-pure-leaf/check.py` (`--clang`, `--matrix`, `--census`), the
   standalone drivers (`sqlite-leaf-check`, `sqlite-matrix-varint`,
   `native-compilers/verify.py`, `julian-day.py`, Batches A–E, `tests/cfront/word-diamond`),
   the standalone Lean replay scripts outside the Lake targets and the `RelatedProofs` axiom
   audit. It rejects changed inputs, bytes and compiler profiles, and matches the SHA-256 of
   both milestone ledgers byte for byte.

```sh
gh workflow run sqlite-replay-ledger.yml --ref <branch>
```

Replay a pull request that changes the replay's drivers, fixtures or pins by hand before it
merges; otherwise the next nightly run reports a regression within a day. A pull request's new
push cancels its running `checks`. A running nightly replay is never cancelled, and manual runs
do not cancel each other.

## CI time budget

The timing check runs after the correctness result. It fails above 300 seconds
or, when the prove job selects the full Lake target list, above 600 seconds.
The full-suite limit also applies to pull requests that select that list.

The [collector](../scripts/check-ci-time.py) takes the union of active job
intervals using each job's latest attempt. It skips jobs that GitHub marks
skipped or that have yet to start. Each interval starts at the job's GitHub
start time and ends at its completion or the time of measurement. Overlapping
jobs count once. A rerun keeps earlier passing jobs that GitHub carries forward.
The summary reports gaps with no active job as waiting time and excludes them
from the budget. The collector's own elapsed time through the measurement counts.

The collector subtracts the union of compilation intervals inferred from
timestamped Lake `Built … (duration)` lines in completed job logs. Setup,
cache restores, no-op Lake walks, and tests still count outside those intervals.

The timing job checks out only `scripts/check-ci-time.py` and fetches the job
metadata and logs from GitHub with read-only permissions. This sparse checkout
leaves check coverage and permissions unchanged. The savings are confined to
checkout on the timing runner. Remote `make check` retains its runtime and
variance.

## Cache and first run

1. A same-repository pull request, a main push, a manual run and the nightly run check on hiloop's
   prove service: the job's small runner chooses the targets, and the worker restores
   from the shared Lake pool (main's build at the nearest published first-parent
   ancestor), builds them with `--wfail` and runs `make check` in the same checkout.
   The runner downloads no toolchain and no build; what the worker built goes to the
   pool. The pool is shared with every repository on the same platform, Lean version
   and archive tool, so the build compiles only what changed since that commit.
2. Lake checks the current input traces. Cache presence never counts as a
   passing test, and all native regression suites still run.
3. Once a main push's CI passed (`result` and `lean` succeeded), CI's `publications` job
   dispatches the Lake pool workflow (`lake-publish.yml`) for its exact commit and sends the
   source CI run ID (`scripts/ci-lake-publication.py`). The publisher verifies that the
   main-push run checked the requested SHA. When run by hand without a commit input, it
   publishes the dispatch's main SHA. Publication stays a
   workflow of its own, so the CI attempt that the time budget and hiloop's CI duration
   breaker measure holds none. The prove worker builds and publishes the commit
   (`hiloop-prove publish-build`): a recorded build of every `make check` target, with a seed
   for hosts that never installed silmaril-lean. Only a publish step that succeeded counts as
   a publication. Every publishing attempt checks the receipts again under the workflow's
   concurrency lock. A commit that is published, or being published, is not dispatched again,
   nor is an older one once a newer one is, since the pool's host seeds are replaced by
   publish time. When main has moved on, the commit is published only if no publication is
   running and none succeeded in the last 30 minutes, because the newer commit's CI starts
   right after and would share the worker with it. A main push is compared with the newest
   commit main's CI checked and published, so a docs-only push that replaced an unpublished
   Lean change still selects `lean`. If the publications can't be read, the push is compared
   with the previous tip and selects `lean`. Pages stays on `push`, beside CI: the Hosted CAS publish
   admits only `push` tokens from `pages.yml`. The
   runner assumes the one pool role, `gha-lean-cas`, which reads the client and puts the
   commit's source tree in the pool. Fork pull requests get no OIDC token: they build on
   a free runner without the pool, which does not fit the automatic limit.

After a toolchain or archive-tool change no published build matches. Run **CI**
manually on **main** with **seed** checked: it builds cold with a 90-minute Lean
limit, runs all correctness checks, and publishes. This explicit manual mode
skips the timing check.

A fork pull request's public Linux runner has four CPUs and 16 GB RAM.
`LEAN_NUM_THREADS=2` limits Lake's worker pool; the native release suites run one
per core.
Logs record available disk and memory, build-tree size and `time -v` results.
The latter reports the largest process RSS, not total concurrent memory.

Thomas owns the manual seed and timing helper. Remove the seed when the standard
Lean action supports main-only publication without it; remove the timing helper when
GitHub supplies a separate elapsed-time check that lets correctness finish.
