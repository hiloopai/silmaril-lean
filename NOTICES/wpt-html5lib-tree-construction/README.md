# html5lib tree-construction cases (web-platform-tests)

`Silmaril/Parse/Html/Browser/Conformance/Tests.lean` copies, verbatim, the
`#data`, `#document-fragment` and `#document` sections of selected cases from
the html5lib tree-construction `.dat` files in
[web-platform-tests](https://github.com/web-platform-tests/wpt) under
`html/syntax/parsing/resources/`, at commit
[`82a2575035700f90c46bdb9cbea4db20a53ac150`](https://github.com/web-platform-tests/wpt/tree/82a2575035700f90c46bdb9cbea4db20a53ac150/html/syntax/parsing/resources).
The files moved there from [html5lib-tests](https://github.com/html5lib/html5lib-tests)
(commit `224991ec10db04f056a89eed8b0bd8695fd2950e`, "Tree construction tests have
moved to WPT").

| File | Licence |
| --- | --- |
| `LICENSE-wpt.md` | web-platform-tests, 3-Clause BSD |
| `LICENSE-html5lib-tests` | html5lib-tests, MIT |

The whole corpus is fetched, not vendored, by
`tests/parse/html-browser-conformance/run.sh`.
