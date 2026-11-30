# Exact nullable and FIRST for the pinned SQLite grammars

The pinned theorems link the source read and elaboration to the exact nullable
nonterminals and FIRST tokens for both SQLite profiles. Each profile has 134
production LHSs, 60 nullable nonterminals, and 626 nonterminal/token FIRST
facts. The proofs also cover arbitrary source-slot suffixes through
`nullableSuffix_exact` and `firstSuffix_exact`.
[Pinned theorems](../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/First/Thms.lean) ·
[Source grammar certificate](sqlite-lemon-source.md)

The witness records a production index for each nullable fact, and a
production and slot index for each FIRST fact. A nullable production must
contain only nonterminals with lower-ranked nullable facts. A FIRST slot
requires a nullable prefix. A terminal or compound slot supplies its own
members, and a nonterminal slot requires the same token at a lower rank.
The checker visits every production to confirm that its nullable and FIRST
consequences occur in the witness. The soundness proof uses induction on
ranks for provenance and induction on source-rule derivations for coverage.
[Checker](../../Silmaril/Formats/Lemon/Table/Construction/First/Defs.lean) ·
[Soundness](../../Silmaril/Formats/Lemon/Table/Construction/First/Thms.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Thms'
```

The scoped check generates candidate facts and their ranks from the ordered
source rules exported by the SHA-256-pinned Lemon tool. It independently
compares the sets with Lemon's native Symbols report and regenerates the
witness modules byte for byte. Lean replays all entries and all productions
against the pinned `Grammar` values. The full SQLite Lemon run shares its
pinned profile exports with this check.
[Generator](../../tools/sqlite-lemon/automaton-certificate.py) ·
[Pin receipt](../../tools/sqlite-lemon/pins.json)

The suffix lemmas provide the FIRST seeds and nullable closure conditions
for lookahead propagation. The [LR(0) proof](sqlite-lemon-construction.md)
supplies the state and item links. Exact propagated lookaheads still need
a kernel instance that checks coverage of all seeds and edges and ranked
provenance for the two complete profile tables.
