# Checked SQLite Lemon LR(0) construction

[The pinned theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Construction/Thms.lean)
certify the reachable LR(0) graph of the grammars read from the public SQLite
source. They use the [source grammar equalities](sqlite-lemon-source.md) for
revision `1e4e45df2465b56feeccc75f413be502768f95a9`. Rule indices address
active productions directly. The production at that index retains its stable
source occurrence ID.

| Profile | Active rules | States | Closure items | Whole-slot edges |
| --- | ---: | ---: | ---: | ---: |
| Default | 412 | 867 | 8,151 | 3,947 |
| Extended | 414 | 879 | 8,435 | 4,003 |

The [generic checker](../../../Silmaril/Formats/Lemon/Table/Construction/Witness/Defs.lean)
checks the initial kernel against all start productions. It checks each LHS
index against the complete list of source rules with that LHS. Within a state,
each expansion cites an already available item with the required nonterminal
after the dot. Every nonterminal after a dot in the resulting row must have an
expansion. These two checks give both directions of the inductive LR(0) closure
relation. Every outgoing slot advances exactly its matching items to a
nonempty target kernel. A compound terminal occupies one source slot and
advances as a unit. The state array covers every index, has unique canonical
kernels, and gives each state other than the initial state a predecessor of
strictly smaller depth.
[Generic soundness theorem](../../../Silmaril/Formats/Lemon/Table/Construction/Witness/Thms.lean)

## Replay and regeneration

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Thms'
```

Lean replays finite group and state ranges against `defaultGrammar` and
`extendedGrammar`. The range proofs compose to cover the entire witness. In
the same check scope, the shell script downloads the SHA-256-pinned Lemon,
template, and grammar, and runs the existing logical identity probe for both
profiles. The generator recovers the exact closure items from expansion
groups and compares them with the complete native item dump. It takes kernels
and edges from the native export, numbers states by kernel order, and produces
the witness modules byte for byte. The full SQLite Lemon suite reuses its
native exports for this check.
[Pin receipt](../../../tools/sqlite-lemon/pins.json) ·
[Generator](../../../tools/sqlite-lemon/automaton-certificate.py) ·
[Native probe](../../../tools/sqlite-lemon/logical-export.inc)

## Downstream proof boundary

`Exact.closure` and `Exact.edges` let a lookahead checker use these row
indices and derive the advance and closure links directly from source slots.
`mem_starts` and `mem_advance` give the corresponding item-level rules.
The [exact nullable and FIRST proof](sqlite-lemon-first.md) supplies the
suffix facts. The [exact lookahead proof](sqlite-lemon-lookahead.md) checks
finite provenance and coverage for all 246,446 default and 257,956 extended
item/lookahead pairs. The [ordered action certificate](sqlite-lemon-actions.md)
checks the surviving cells against the source candidates.
[Certificate plan](https://github.com/hiloopai/silmaril-lean/blob/85985e0ca6b4d63c958d51195dd05cfd1b2692dd/docs/projects/sqlite-lemon-certificate.md)
