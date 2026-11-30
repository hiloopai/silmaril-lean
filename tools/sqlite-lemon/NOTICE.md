# SQLite and Lemon notice

The checks fetch the SQLite public-domain grammar, Lemon generator and parser
template, and SQLite source archive listed in [pins.json](pins.json). These
downloads retain the upstream notices, including the public-domain dedication
in the grammar and generator. The Lean certificate embeds the pinned grammar
verbatim in its source literals and retains its dedication. Any separately
licensed files in the SQLite archive retain their own notices. The checks
generate probe changes in a temporary directory. Silmaril's
[MIT license](../../LICENSE) covers the test fixtures and Lean implementation.
[SQLite copyright and dedication](https://sqlite.org/copyright.html)
