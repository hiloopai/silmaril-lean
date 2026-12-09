# Browser HTML conformance check (opt-in)

Runs `Silmaril.Parse.Html.Browser` on every html5lib tree-construction case and
checks the outcome against a committed summary.

```sh
make html-browser-conformance            # or: tests/parse/html-browser-conformance/run.sh
tests/parse/html-browser-conformance/run.sh --update   # after reviewing a change in the summary
```

`make check` never runs it and never fetches anything; the vendored subset in
`Silmaril/Parse/Html/Browser/Conformance/Tests.lean` runs in every build. It
needs `git` and network access the first time. Downloads go to
`$HTML_BROWSER_CONFORMANCE_DIR` (default `.lake/html-browser-conformance`).

## Pins

| What | Pin |
|---|---|
| Fixtures | `web-platform-tests/wpt` at `82a2575035700f90c46bdb9cbea4db20a53ac150`, `html/syntax/parsing/resources/*.dat` (sparse checkout, verified `HEAD`; SHA-256 of the concatenated files in `expected-summary.txt`) |
| Standard | WHATWG HTML commit snapshot `64e7a7220b68a4eb36b7506272b67b737f7b4de0`, as pinned in `Silmaril/Parse/Html/Browser/Defs.lean` |

The `.dat` files moved from html5lib-tests to WPT in 2026 (html5lib-tests commit
`224991ec10db04f056a89eed8b0bd8695fd2950e`); html5lib-tests no longer carries them.

## What runs

`Driver.lean` reads each case (`Conformance.parseDat`), parses `#data` as a
document or, with `#document-fragment`, as a fragment, renders the result in the
html5lib format (`Conformance.dump`) and prints one verdict per case:

* `pass`: the rendering equals `#document` exactly;
* `pass repair-sensitive`: as `pass`, and the non-standard `Repair.closeToMatch`
  gives a different tree, so the case exercises the adoption agency algorithm or
  formatting reconstruction;
* `unsupported <reason>`: the parser declined (`Browser.Unsupported`);
* `skip script-on`: the case requires scripting, which is not modelled;
* `MISMATCH` or `rejected`: a different tree, or a resource-bound rejection.

`run.sh` fails on any `MISMATCH` or `rejected` verdict, and when the per-file
and total counts differ from `expected-summary.txt`.

`vendor.py` regenerates the vendored subset from the verdicts:
`python3 -I tests/parse/html-browser-conformance/vendor.py <wpt>/html/syntax/parsing/resources .lake/html-browser-conformance/verdicts.txt Silmaril/Parse/Html/Browser/Conformance/Tests.lean`.
