# Kernel replay of the SQLite Lemon normalized boundary

The SQLite [normalized theorems](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Normalized/Thms.lean)
close `Policy.check = true` and `QueryAgreement` for the complete admitted
default and extended normalized inputs. The policy and runtime queries for
each input use the corresponding pinned grammar from
[the SQLite source certificate](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Pinned/Thms.lean).
The exported acceptance theorems quantify over every complete token stream,
EOF payload, positive fixed capacity, and per-push fuel bound. The trace
records executed callbacks, projecting transparent folds out of their
values, while the derivation restores those nodes and preserves the original
token yield. Rejection, invalid lookup, overflow, and fuel exhaustion remain
distinct results of the interpreter.

The admitted data consists of the sparse direct and default rows at logical
state indices, nonterminal gotos, reverse edges grouped by target control,
and occurrence-labeled fold chains. State indices with elided rows remain
holes. The domain check covers every stored block and every active occurrence,
including pending controls without an incoming edge. For each control, replay
checks the stored action and goto targets, all affected windows up to the
reduction arity, each folded RHS and LHS against source metadata, and the
start edge. All actual shift and goto edges must be present in the reverse
graph. Additional reverse edges would have to satisfy the same window and
start obligations. The normalized queries and the grammar policy are
projections of the same sparse state rows. The agreement proof relates those
projections through direct, fallback, wildcard, and default lookup, with
separate cases for pending reductions, missing controls, and unknown keys.

| Admitted profile | Logical state slots | Retained rows | Active occurrences | Indexed control limit |
| --- | ---: | ---: | ---: | ---: |
| Default | 867 | 600 | 412 | 1736 |
| Extended | 879 | 611 | 414 | 1760 |

Data access uses 32-entry blocks. Each profile proves 14 adjacent kernel
equalities over 128 control indices apiece. The last interval includes the
unused tail after the checked finite domain. There is no enumerated
control-by-terminal matrix and no bound on the number of tokens in the
stream theorem.

The normalized theorem statements admit these row artifacts as boundary
data. Provenance from LR(0), LALR and ordered precedence witnesses belongs at
the input boundary. Agreement of emitted C data belongs at the query
boundary. The public signatures expose `defaultInput`, `extendedInput`,
`defaultQueries`, and `extendedQueries` as the composition points. The
existing `Agreement table policy` specializes `QueryAgreement` to
`table.queries`.

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Thms
bash tools/sqlite-lemon/normalized-input.sh
```

The second command regenerates the two committed data modules from the
hash-pinned Lemon identity export and compares them byte for byte. It uses the existing
source-based LALR constructor and normalizer, which propose data for review.
The first command checks the local obligations with the Lean kernel. The
replay tactic supplies a reflexivity term at each closed equality, so the
kernel verifies that the left side reduces to `true`. Executable comparison
and the native generator supply no proof terms.
