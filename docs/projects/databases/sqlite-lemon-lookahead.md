# Exact lookaheads for the pinned SQLite Lemon grammars

The kernel theorems connect the public source read to the exact propagated
lookahead set at every item of every reachable state in both SQLite profiles.
The item address is the state number in kernel order paired with its index
in the sorted LR(0) closure. Bit zero is EOF. Named terminal bits are
given by `tokenIndex`, using the source grammar's declared terminal order.
[Pinned theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Lookahead/Thms.lean) ·
[Checked LR(0) rows](sqlite-lemon-construction.md) ·
[Exact nullable and FIRST](sqlite-lemon-first.md)

| Profile | States | Items | Propagation edges | Item/lookahead pairs | Ranked groups |
| --- | ---: | ---: | ---: | ---: | ---: |
| Default | 867 | 8,151 | 11,851 | 246,446 | 47,179 |
| Extended | 879 | 8,435 | 12,280 | 257,956 | 49,055 |

## Source links and least propagation

The source checker first verifies its indexed copies of the sorted item rows,
slots after the dot, and nullable and FIRST facts for suffixes after
nonterminals. The
suffix theorem states their meaning against the source productions. Initial
kernel items are seeded with EOF. Each item predicting a nonterminal seeds
that nonterminal's dot-zero productions with FIRST of the following suffix.
Whole-slot advance propagates lookaheads to the target items, and a nullable
suffix also creates propagation links to the predicted productions.
[Source graph and checker](../../../Silmaril/Formats/Lemon/Table/Construction/Lookahead/Defs.lean) ·
[Source soundness](../../../Silmaril/Formats/Lemon/Table/Construction/Lookahead/Thms.lean)

The propagation checker verifies that every seed bit occurs in its node and
every propagated bit occurs at the target. It also checks that each node's
mask is the union of its provenance groups. Each group is contained in the
local seed mask or in a strictly lower-ranked group on an incoming edge.
Induction on rank gives a finite derivation for every listed bit. Induction
on derivations proves that all reachable bits occur in the witness.
[Propagation checker](../../../Silmaril/Formats/Lemon/Table/Construction/Propagation/Defs.lean) ·
[Least-propagation theorem](../../../Silmaril/Formats/Lemon/Table/Construction/Propagation/Thms.lean)

## Replay and regeneration

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Thms'
```

The native check builds Lemon from the public SHA-256-pinned source. It
proposes masks and ranked groups from the ordered source rules, kernels,
items, and transitions. It compares every proposed lookahead set with the
complete native export and regenerates both Lean data modules byte for byte.
The full SQLite Lemon check shares its exports across the construction
certificates.
[Generator](../../../tools/sqlite-lemon/automaton-certificate.py) ·
[Pin receipt](../../../tools/sqlite-lemon/pins.json)

To time a fresh kernel replay with the input modules already built, run the
proof files directly. Each invocation rechecks all chunks for that profile.

```sh
for profile in Default Extended; do
  time lake env lean -DwarningAsError=true \
    "Silmaril/Proofs/Formats/Sqlite/Grammar/Lemon/Pinned/Lookahead/$profile.lean"
done
```

The [ordered action certificate](sqlite-lemon-actions.md) consumes these exact
item lookaheads for reduction candidates and checks the precedence survivors
for both profiles.
