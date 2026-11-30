# Wiki fixture

Two revisions of a core-Lean project (term-mode proofs, no Init constants in any statement or proof)
with theories `Wiki.Order` and `Wiki.Relation`, as specified in the P10 design. `v1/` and `v2/` are
the two trees; `v2` renames `le_trans3`'s binders, flips `R_symm`, fixes `R_swap`'s proof and adds
`le_trans4`. Toolchain `leanprover/lean4:nightly-2026-10-30`.

- `build-repo.sh <dest>`: the fixture Git repo (SHA-1), commit 1 = `v1/`, commit 2 = `v2/`, fixed
  identity, dates, messages and 0644 modes; prints both commit and tree OIDs.
- `exports/v1.ndjson`, `exports/v2.ndjson`: lean4export 3.1.0 exports of every fixture declaration;
  `exports/<version>/<theorem>.ndjson`: one theorem and its transitive dependencies.
- `exports/negative/`: three variants of genuine exports, written by the same serializer
  (it reproduces all nine lean4export files byte for byte). Two must be rejected and one accepted.
- `expected.json`: OIDs, toolchain and checker identities, export SHA-256s, alpha-equivalence
  observations and every checker verdict with its exact output, exit code and time.

## Rebuild and re-check

    python3 -I fixture.py all    # tools, build, export, negatives, check, summary

Each step can also run alone (`python3 -I fixture.py check`). Scratch goes to `$FIXTURE_SCRATCH`
(default `.scratch/` next to the script); `$LEAN_TOOLCHAIN_DIR` defaults to the elan toolchain directory.
`$FIXTURE_SUMMARY` overrides the default scratch summary path.
`tools` builds nanoda_bin 0.4.32 from ammkrn/nanoda_lib `0da9f98f` (`cargo build --release --locked`)
and fetches cov-kernel-checker `aab74aaa` after verifying the release archive's SHA-256. `build`
runs `build-repo.sh` twice, requires identical OIDs, and builds each commit twice with
`lake build --wfail`. `export` requires both builds to export identical bytes. `check` fails on any
unexpected verdict. To re-run one checker by hand, with the toolchain `bin/` first on `PATH`:

- nanoda (bundled 0.4.17 or pinned 0.4.32): `nanoda_bin config.json` with `export_file_path`,
  `permitted_axioms` = the seven fixture axioms, `"unpermitted_axiom_hard_error": true`, and
  `"print_axioms": true, "pp_to_stdout": true` so the output lists the admitted axioms.
- leanchecker on an export: `leanchecker --from-export exports/v1.ndjson`.
- leanchecker on a build: `lake env leanchecker --verbose Wiki` in the built project. Name the
  module: with no argument and no `lake-manifest.json` it replays every module on the search path.
- cov-kernel-checker: `cov-kernel-checker lean-check replay-built --fresh --jobs 3 --project .
  --modules modules.txt` (`Wiki`, `Wiki.Order`, `Wiki.Relation`) in the built project. State goes to
  `.lake/declaration-replay`; no receipt cache or S3 is used.

## Facts consumers must not miss

- lean4export shares alpha-equivalent expressions across declarations within one file, so the
  binder names it records belong to whichever declaration was exported first. In `v1.ndjson`,
  `le_trans3'`'s type is `le_trans3`'s node (binders `a b c d`). In v1, `R_swap`'s statement is
  alpha-equivalent to the axiom `R_symm`, so even `v1/R_swap.ndjson` records it with `x y`. Do not
  derive source aliases from exports.
- Every `→` binder is named `a._@._internal._hyg.0`, which has a numeric component. Constant names
  in the fixture never have one.
- Both nanoda versions reject an ill-typed declaration by panicking (exit 101). A type mismatch
  reports only `assertion failed: self.def_eq(u, v)` and names no declaration. Parse errors and
  unpermitted axioms return errors (exit 1). The toolchain's bundled `nanoda_bin` is 0.4.17, not
  the pinned 0.4.32.
