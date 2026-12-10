# SQLite Lemon normalized-to-emitted bridge

[The bridge theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/Emitted/Thms.lean)
identify the complete `PushQueries` of each emitted normalized snapshot
with the corresponding sparse grammar-certificate queries. Both interfaces
use logical state identities and source occurrence IDs. The snapshot packs
symbol codes and lists its retained rows in C state order. The replay input
uses named cells and addresses its rows by logical state, with holes where
states were elided.

The finite checker covers every logical state, including holes. It checks
the exact default and named direct cells, uniqueness of symbol codes, row
identities, and production occurrences, and both inclusions of the terminal
alphabet. The proof relates sparse cells to the snapshot's dense array
updates and symbol map construction. It covers all missing states, direct
cells and names. Terminal lookup has the same direct, fallback, non-EOF
wildcard, and default priority on each side. Goto misses remain missing.
Pending reductions and the accept and invalid controls use the shared push
adapter.

Each profile replays 14 adjacent blocks of 64 logical indices in the
kernel, covering 867 default or 879 extended logical slots. Both finite
inputs were certified by the [emitted control proof](sqlite-lemon-emitted-control.md)
and [normalized policy proof](sqlite-lemon-normalized.md) at their respective
interfaces. The pinned normalization image connects the precedence-resolved
source rows to the same policy inputs. The public umbrella ties that
lineage to bounded source-loop acceptance.
[Pinned normalization](lemon-logical-normalization.md) · [Grammar-to-source theorem](sqlite-lemon-grammar-source.md)

`Profile.replay_machine_eq` and `Profile.replay_syntaxHooks_eq` rewrite
the machine and hooks used by sequence and source-loop consumers.
`Profile.source_replay_machine_eq` also carries the emitted-data machine
equality through the bridge. `Profile.replay_checked` and
`Profile.replay_agreement` supply the policy premises for source-loop
acceptance directly. `Profile.replay_run_eq` covers every syntax
report, including unsuccessful calls, and `Profile.replay_accepted_iff`
exposes the checked grammar tree, yield, and callback trace at the emitted
snapshot boundary.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Thms
```
