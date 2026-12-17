# Continuous integration

`CI` is the automatic entry point. Small reusable workflows keep each check
readable. The [path filters](../.github/paths-filter.yml) select the checks; a
manual `CI` run selects all of them. Its optional `seed` input permits a cold
build. Normal runs keep the automatic time limits. Draft pull requests run selected helper, probe and
development-environment checks, but defer the full Lean build until ready.

| Check | Work | Automatic timeout |
| --- | --- | --- |
| Lean and native | `make check` on what the diff can change, staged CLI smoke | 30 minutes on prove; 90 on main pushes and seed dispatches; 15 on fork pull requests |
| Nightly | The full `make check` on main | 15 minutes |
| LPS reality probes | Offline fixtures, 49 native probes, mutation/live tests | 5 minutes |
| Development environments | Docker and Nix cross-tool smoke, in parallel | 10 minutes each |
| CI helpers | Python tests for CI, build scope and corpus evidence | 2 minutes |
| CI | Require every selected check to pass | 1 minute |
| CI time budget | Enforce the timing limits below after correctness checks finish | 2 minutes |
| SQLite strict replay | `checks`: Python and Git checks of the frozen ledger inputs on pull requests that touch them; `strict`: cold rebuild and kernel replay, nightly on main or by hand | 5 minutes; 75 minutes |
| Life retained source pin | Check the retained LeanTheory tag on pull requests changing the manifest, either Life workflow or the pin script | 5 minutes |
| Life universality cold build | Check the tag, then [build and audit the Life proof from source](projects/computability/life-universality.md#checking), nightly or by hand | 150 minutes |

`make check` builds the full Lean library and native tools with `--wfail`. It runs
the layout, process facts, header, SHA artifact, x86 catalogue and offline LPS
checks, then all 18 native release suites. These checks use one build tree.
Independent jobs run in parallel.

On same-repository PRs selecting Lean alone, the [helper filter](../scripts/ci-proof-only.py)
checks the complete merge diff against the first parent. It can skip the helper runner
for ordinary additions and edits to SSA, DWARF, Lem, PwT, Parquet or Feather modules
with listed documentation and test files. Any other path, deletion, rename, mode
change or missing diff keeps helpers. Forks, main and manual runs keep helpers.
The `CI` result requires Lean to pass before accepting a skipped helper job.
The filter leaves Lake targets and `make scope`'s exclusion guard unchanged.
If a new helper reads files in these topics, narrow the filter when adding the test.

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

`cov-lake-cache scope --exclude` drops a changed file even when Lake reads it, so `make scope`
first runs `scripts/check-scope-exclusions.py`. It fails when an exclusion (a Git
`:(top,glob)` pathspec) covers a file Lake reads:
- a Lake configuration or toolchain file (`lakefile.toml`, `lakefile.lean`,
  `lake-manifest.json`, `lean-toolchain`), or a `[[require]]` path dependency;
- a module of a `lean_lib` or `lean_exe` (Lake's `A.*` is A and its submodules, `A.+` only its
  submodules);
- a `needs` input, honouring an `input_dir`'s extension filter;
- a file a module names with `include_str` or `include_bytes`, or with any other path-like string
  literal outside comments, such as `wat3_files!` and `blake3_pages_def … from_file`, which
  `cov-lake-cache` does not know.

Paths that need not exist yet are matched by Git itself. A file an executable reads only when it
runs looks like a build input too; do not exclude it, since a check recipe may run that
executable (as `sqlelf-check` reads `policy.toml`). Accepted inputs are listed with their reason
in `SCOPE_EXCLUDE_ALLOW`. When selected, CI helpers also test the Makefile's list
together with the workflow's additions. The Lem, HOL4 and Isabelle drivers and fixtures in
`tests/lem`, `tests/hol4` and `tests/isabelle` are excluded: the logic guides run them by hand
against pinned external provers, and no check recipe reads them.

Keep a probe used only by a guide beside that guide under `docs/`, as with the
[DWARF layout probe](ssa/dwarf/types.md#reproduce). An unrecognized C file under
`tests/` selects every target on a Lean change even if no check runs it. If a
check starts reading the probe, move it out of `docs/` and declare its inputs
in the path filter and Lake or the check recipe's scope.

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

The timing job checks out only `scripts/check-ci-time.py` and reads job metadata
from GitHub. For a successful PR matching the helper filter, the collector first
counts all active time, including compilation. If that upper bound fits the
selected limit, it reports the bound and downloads no logs. Otherwise it
fetches logs and applies the usual compilation deduction.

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
