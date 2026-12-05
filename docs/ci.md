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
| Development environments | Docker and Nix cross-tool smoke, in parallel | 10 minutes each |
| CI helpers | Cache credential/path tests and timing tests | 2 minutes |
| CI | Require every selected check to pass | 1 minute |
| CI time budget | Enforce the timing limits below after correctness checks finish | 2 minutes |
| SQLite strict replay | Cold rebuild and kernel replay of the pinned SQLite ledger, when routed (below), nightly on main, or by hand | 75 minutes |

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

## SQLite strict replay

[`sqlite-replay-ledger.yml`](../.github/workflows/sqlite-replay-ledger.yml) rebuilds the pinned
SQLite artifacts in the pinned compiler image and replays the ledger from a cold Lean build:
about 40–65 minutes. It runs in three ways:

- **Pull requests.** Every ready pull request runs the `route` job, about a minute.
  [`route.py`](../tools/sqlite-replay-ledger/route.py) diffs the merge commit against its
  base with Git, so no limit applies to the number of changed files. A rename counts as
  both of its names. The `strict` job runs when any changed path is one of these:
  - a replay workflow, driver, recipe, fixture or pin. These are the former `paths` filter
    (`tools/sqlite-*`, `corpus/**/sqlite`, `examples/sqlite-source-spec`, `Replay.lean`
    and the workflow), plus `tests/cfront/word-diamond`.
  - a Lean module in the import closure of
    [`roots.txt`](../tools/sqlite-replay-ledger/roots.txt), at the base or at the head.
  - a file that a closure module names, or a `needs` input of its library.
  - a file, or a directory at least two levels deep, that the code under those driver paths
    names by path: the scripts the drivers run and the data they read.
  - `lakefile.*`, `lake-manifest.json` or `lean-toolchain`.
  - any other path under the former module filters (`*Sqlite*`, `LeafBundle`, `PureLeaf`,
    `TranslationRecord`), unless it is an added Lean module that the closure does not reach.

  If the router or its tests fail, or it reports nothing, the replay runs. The base's
  router decides, when the base has one, before any of the pull request's code runs. This
  is a conservative path and import check, not a model of the build graph; the nightly
  run is its backstop. After each replay, `route.py --check-built` fails if Lake built a
  workspace module outside the closure of `roots.txt`. Add the new roots there.
- **Nightly on main** at 06:43 UTC. This is a backstop, not a substitute for the pull
  request's own run.
- **By hand:** run **SQLite strict replay** from the Actions tab, or
  `gh workflow run sqlite-replay-ledger.yml --ref <branch>`.

Scheduled and manual runs always replay, and never cancel each other or a pull request's
run. A new push cancels only that pull request's earlier run. Each replay uploads
`sqlite-strict-replay`: the log, both ledgers with `SHA256SUMS`, and `run.json` (event,
ref, commit, workflow commit, run and attempt). Pull-request artifacts are kept for 14 days,
scheduled and manual ones for 30.

A red nightly appears on the workflow's Actions page (filter by event `schedule`) and on
main's commit status. Handle it like a failing main check: open an issue that links the
run, for the replay ledger's maintainers. The CI owner below triages workflow faults.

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
