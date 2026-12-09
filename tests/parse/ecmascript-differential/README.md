# ECMAScript differential check (opt-in)

Compares `Silmaril.Parse.EcmaScript` with a pinned external parser and with
pinned Test262 expectations, and checks the outcome against a committed report.

```sh
make ecmascript-differential            # or: tests/parse/ecmascript-differential/run.sh
tests/parse/ecmascript-differential/run.sh --update   # after reviewing a change in the report
```

The check is opt-in. `make check` and `lake build` never run it and never
fetch Node packages. It needs `node`/`npm` (the `cross-test` devcontainer pins
Node 24.10.0), `git`, and network access the first time. Downloads go to
`$ECMASCRIPT_DIFF_DIR` (default `.lake/ecmascript-differential`), never into the
source tree.

## Pins

| What | Pin |
|---|---|
| Oracle | acorn 8.19.0, `ecmaVersion: 2026`, installed by `npm ci --ignore-scripts` from `package-lock.json` (integrity `sha512-oJlA3XiR…`); `oracle.mjs` refuses any other version |
| Test262 | `tc39/test262` at `169bb1606b2fa39589677883e833eb5ebf210cd9`, the directories listed in `config.json` (sparse checkout, verified `HEAD`) |
| Generated samples | seeds, counts and grammar version in `config.json` (`generate.mjs` is deterministic in the seed; a new grammar version leaves the samples of older seeds unchanged, so their verdicts stay comparable across parser changes) |
| Language reference | ECMA-262 17th edition, as pinned in `Silmaril/Parse/EcmaScript/Defs.lean` |

## What runs

1. `harness.mjs selftest` checks the ESTree normalizer against
   `normalization.jsonl`.
2. `harness.mjs prepare` writes one corpus from these suites:
   - `normalization`: the goldens;
   - `curated`: `curated.jsonl`, grouped by ECMA-262 clause;
   - `generated:<seed>`: the seeded samples, a third of them mutated;
   - `test262`: the configured directories, minus `_FIXTURE` files and
     `noStrict` tests (the Script profile is strict).
3. `Driver.lean` runs the Silmaril parser on every case and prints
   `Silmaril.Parse.EcmaScript.Sexp.program` or the error.
4. `harness.mjs report` compares each case with acorn and writes
   `report.json`. It exits non-zero if any of these happens:
   - Silmaril accepts a program that acorn rejects. A Script must parse under
     acorn both as sloppy and as strict code, matching the Silmaril profile.
   - Both accept a program but their trees differ.
   - Silmaril accepts a program whose ESTree the strict normalizer refuses.
   - Silmaril accepts a Test262 test whose expected outcome is a parse-phase
     error.
   - A normalization golden fails on either side.
   - The report differs from `expected-report.json` (seeds, sample counts,
     per-suite SHA-256 of the cases, verdict counts, grouped gaps).

## Tree normalization

Both parsers' trees are printed in the S-expression format of
`Silmaril.Parse.EcmaScript.Sexp` and compared as strings.

- **ESTree side (`normalize.mjs`):** strict. Each accepted node type has a fixed
  field set, and every field is either encoded or checked to have the value
  the slice implies (`computed`, `optional`, `generator`, `kind`, `method`, …).
  Anything else throws `Outside` with a reason.
- **Lean side:** `Silmaril.Parse.EcmaScript.Sexp`, which is total.
- **Goldens:** `normalization.jsonl` pins both. Its in-slice goldens are also
  `#guard`s in `Silmaril.Parse.EcmaScript.Sexp.Tests`, so the Lean side is
  checked in every build.

## Reading the report

- `suites.*.acornOnly.outside` counts programs acorn accepts that use syntax
  outside the slice, keyed by the normalizer's reason.
- `suites.*.acornOnly.inSlice.byLeanError` counts programs within the
  normalizer's shapes that Silmaril still rejects, keyed by Silmaril's error.
  Each group is a documented profile choice (for example `await` as a Script
  identifier, HTML-like comments, escaped identifiers).
- `test262.byDirectory` gives negative/positive totals per configured directory.
- `test262.positive.acornRejects` lists positive Test262 tests that the oracle
  itself rejects (for example `import defer`/`import source` proposals).

## What this does not show

Agreement on the generated samples is evidence about the inputs the generator
produces, not a proof of soundness or completeness. Test262 adds independent
expectations for the curated directories only. acorn is a reference
implementation, not the specification. Where it and Test262 disagree, the
report lists the disagreement rather than resolving it.
