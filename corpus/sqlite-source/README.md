# Historical SQLite call-graph inputs

These are the upstream library amalgamations for SQLite 3.22.0 and 3.40.1.
Each archive contributes only `sqlite3.c`, which contains the public header
and library code. Its embedded SQLite blessing records the public-domain
dedication. The 3.54.1 replay uses the existing `corpus/sqlite/upstream` copy.
[Corpus policy](../UNDER-TEST.md) · [SQLite copyright](https://sqlite.org/copyright.html)

3.22.0 predates window functions. 3.40.1 provides a later comparison with
window functions and built-in JSON. The same baseline and FTS5/RTree
preprocessor configurations run on all three releases.
[3.22.0 release](https://sqlite.org/releaselog/3_22_0.html) ·
[Window-functions release](https://sqlite.org/releaselog/3_25_0.html) ·
[Built-in JSON release](https://sqlite.org/releaselog/3_38_0.html) ·
[3.40.1 release](https://sqlite.org/releaselog/3_40_1.html)

[package.toml](package.toml) pins the official URLs and archive SHA-256
digests. To verify a copy, download and hash the archive, extract the
matching `sqlite3.c` member, and compare it byte-for-byte to the file under
`upstream/`. From this directory, `sha256sum -c upstream.sha256`
verifies the committed files. [Exporter and replay](../../tools/c-call-graph/README.md)
