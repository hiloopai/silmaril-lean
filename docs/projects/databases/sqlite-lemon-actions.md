# Checked ordered logical action rows for SQLite Lemon

The source theorems certify the logical cells at Lemon's FindActions boundary
for both pinned SQLite profiles. The rows use native symbol order, and
each cell retains the complete list of surviving actions in precedence
order. The coverage theorem quantifies over **every state index and key**.
[Pinned theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Actions/Thms.lean) ·
[Generic checker](../../../Silmaril/Formats/Lemon/Table/Construction/Actions/Defs.lean) ·
[Soundness](../../../Silmaril/Formats/Lemon/Table/Construction/Actions/Thms.lean)

| Profile | States | Symbol codes | State/key cells | Nonempty | Empty |
| --- | ---: | ---: | ---: | ---: | ---: |
| Default | 867 | 322 | 279,174 | 12,215 | 266,959 |
| Extended | 879 | 323 | 283,917 | 12,458 | 271,459 |

The checker generates the entire candidate list from the checked LR(0) rows,
the exact lookahead bits, and the source grammar. Each whole-slot edge
contributes its shift keys. The initial row accepts on the start nonterminal.
Every complete item contributes a reduction on each of its lookaheads.
Reduction priority comes from the production's checked precedence token.
The source occurrence IDs increase in active rule index order, and the
sorted item rows therefore visit completed rules in occurrence order.
[LR(0) witness](sqlite-lemon-construction.md) · [Lookahead witness](sqlite-lemon-lookahead.md)

The sparse support check requires a symbol index for every source candidate
before conflict resolution. It checks the complete ordered output list.
At a key outside the support the source candidate list is empty, so the
survivor list is empty too. This covers both absent profile cells and other
key names, as well as indices outside the state domain. The pin includes an
interned `part_opt` symbol with empty cells. The ordered comparison visits
remaining live entries in order. At equal nonassociative precedence the
shift becomes an explicit error and the reduction remains available for
subsequent comparisons.

## Interface to normalization

`Pinned.Actions.Default.rows` and `Pinned.Actions.Extended.rows` have type
`Array (List (Key × Action))`. Each profile also exposes `symbols : List Key`
in native symbol order. Shift targets use the certified source kernel
indices. Reductions carry stable source `RuleId` values. The normalization
witness in #5921 accepts the rows after its checked
`StateOrder.relabel` and takes the profile's symbol list alongside them.
`Actions.rows_at` exposes each blocked witness row for local kernel replay.
[Normalization interface](https://github.com/hiloopai/silmaril-lean/pull/5921)

An empty logical cell supplies an empty survivor list. The downstream
`Normalization.prepareRow` chooses the first eligible reduction of maximum
frequency, applies wildcard inhibition, and removes reductions selected
as the row default. Auto-reduction, shift substitution, and goto folding
then operate on that prepared row.
[Downstream default selection](https://github.com/hiloopai/silmaril-lean/blob/2ec10de0c/Silmaril/Formats/Lemon/Table/Runtime/Normalize/Certificate/Defs.lean)

## Reproduction

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Thms +Silmaril.Formats.Lemon.Table.Construction.Actions.Tests'
```

Scoped CI regenerates the complete ordered rows from Lemon's public
SHA-256-pinned FindActions export and checks both generated modules
byte for byte. Lean independently checks the source candidates and
ordered output. The full SQLite Lemon suite reuses its native exports.
[Generator](../../../tools/sqlite-lemon/automaton-certificate.py) ·
[Pin receipt](../../../tools/sqlite-lemon/pins.json)
