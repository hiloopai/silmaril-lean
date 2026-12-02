# Milawa Level 11 split tactics

Import `Silmaril.Logic.Milawa.Level11.Split.Thms` for the standalone typed
`SPLIT-FIRST` and `SPLIT-ALL` guards and backward proof-vector contracts.
The reference is ACL2 **8.7**, commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. Both names are tactic cases within
`TACTIC.COMPILE-SKELETON`. [Skeleton dispatch][compiler]

| Pinned source file under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| [`tactics/split-first.lisp`][first] | `f3f027ff6eafc2503801d8cec2a8709864bcf51db3a8baf4d6f3251b3fca8814` |
| [`tactics/split-all.lisp`][all] | `951c5396630cced266eab1118cb333d26d458d36e1511ed50c7846708806a501` |
| [`tactics/partition.lisp`][partition] | `1004613b8110a1773cd83a9cf5a71eeef2ce8679f70e107c6de9f7d179401bce` |
| [`tactics/compiler.lisp`][compiler] | `6adf6485ef176ce5c310d8b890797a45245a131242ec81654309257d0bf60a15` |
| [`clauses/split.lisp`][construction] | `8627c36719bf2e5eb8b2b369d5740c0e89877b7ea1a502cdb283ffff322f1ff5` |
| [`clauses/split-bldr.lisp`][builder] | `59bf6af811f3c402248271dbd432005566248bc9ef5336996ea72d4c58c6ae8d` |
| [`clauses/clean-clauses.lisp`][cleaner] | `b271c85672bf76529316e07b457a62b26ddce99e054cd53d6cfae369d5c237b1` |
| [`levels/level11.lisp`][wrapper] | `25453e76f9a639a0682984d3d6efb8e30004c8cb380edf5ddc8eeb7f74fb238f` |

## Guards and proof partitions

The extras records retain the source four-tuple shape on typed appeals.
They carry the Boolean lift flag, two natural bounds and either one natural
split length or the exact list of lengths. The two functions are the
method-specific guards reached after dispatch. Proper typed clause lists
represent the result of the source `list-fix` and `list-list-fix`.

- `SPLIT-FIRST` requires an old first clause, its split progress bit,
  the exact length of its residual list, and current goals equal to those
  residuals followed by the entire old tail. `first_iff` proves equivalence
  to the source's separate checks on `firstn` and `restn`. The backward
  compiler gives exactly the first `n` appeals to the old first clause's
  builder, then prepends the result to the original remaining appeals.
  `first_complete` proves that equality on appeals, including duplicate
  conclusions in the untouched tail. [First guard and compiler][first]
- `SPLIT-ALL` requires progress in at least one row, one residual length
  per old goal, and the concatenation of the residual rows in old-goal
  order. Rows with zero residuals and rows that made no progress each
  retain one length entry and one builder call. `all_iff` characterizes the
  guard. `partition_length_guard` supplies the source sum-of-lengths
  requirement and `partition_matches` proves exact per-row child claims
  and concatenation back to the original appeal list. `all_complete`
  proves that the compiler uses precisely these rows. [All guard and compiler][all] · [Partition][partition]

The source uses zero for an **unbounded** lift or split. A positive bound
is passed unchanged. The lift flag controls whether lifting occurs at all.
Progress can come from cleaning that changes the raw
frontier, splitting that returns something other than a singleton containing
the reversed lifted clause, or enabled lifting that changes the reversed
original clause. The cleaner restores the raw frontier when it detects
an unprovable empty survivor. The source length shortcuts are consequences
of the corresponding list inequalities. [Split construction][construction] · [Cleaner][cleaner]

## Clause builder and wrapper facts

`Construction` takes the source options and returns the progress bit
and ordered residual clauses. The tactic module takes this construction
and an executable `Builder` as parameters. The backward completeness
theorems take `BuilderComplete`, source guard acceptance, the old goals'
arity check, and the checked current vector. The guard computations
are independent of the builder and of whether it can produce a witness.

`Silmaril.Logic.Milawa.Level11.Split.Level7.Thms` attaches this interface
to Level 7 as landed at `8b18f0d09b`. `Level7Adapter.firstOk` and
`allOk` are executable specializations of the local guards. They reuse
`Level7.liftClause`, `Level7.sourceLimit`, `splitFrontier`, and
`cleanFrontier`. `goals_eq` identifies the result with
`Level7.residuals` for every clause and option tuple.
`first_witness` and `all_witness` prove checked backward completeness
through `Level7.check_witness`. The ordered row relation records each
exact child slice, the Level 7 guard, and the checked same-context
parent. The theorems take the inherited Level 6 context and no builder
argument. [Landed Levels 6–7 port](https://github.com/hiloopai/silmaril-lean/pull/7020)

Both source tactic compilers inherit exactly the five axiom and twenty
theorem memberships of `clause.split-bldr`. `clause.split-list-bldr`
introduces no further membership. The source proof theorems also use
the first-binding arities `IF=3`, `IFF=2`, `NOT=1` and `EQUAL=2`.
These memberships and arities are already supplied by the inherited
Level 6 gate used by the staged witness port. The cumulative
`level11.static-checksp` checks eight axioms and forty-three theorems,
ten named arities, the arity map shape, well-formed definitions in the
axiom table, and the world-list shape, arities and environment.
The standalone split tactic guards have no such wrapper tests.
[Split builder registration][builder] · [Skeleton registration][compiler] · [Level 11 wrapper][wrapper]

## Skeleton integration

The typed skeleton has two split constructors, with the fourth extras
field carried as either a single length or a list of row lengths.
`Tactic.sourceStepOk` uses the executable Level 7 specializations.
`sourceLevel` checks the typed source guard and the given Level 1 child
forest. `source_level_accepts_iff` states its exact acceptance criterion.
The backward history proof applies `first_witness` or `all_witness` at
each split step. `check_witness` returns an existential checked Level 1
appeal in the same context, and `check_sound` gives model validity.

The cumulative wrapper can call this witness theorem after projecting
`CompilerContext`. Its pinned table of eight axioms, forty-three
theorems and ten first-binding arities supplies the inherited Level 6
context and the existing CLEANUP and USE bridge facts. The wrapper's
definition, world and recursive dispatch checks are separate. [Level 11
static checks][wrapper]

The existing `compile` and `level_refines` are the executable witness
path for their earlier slice. An executable reducer for these split
tactics would need a function from a context, split options, old clause
and ordered Level 1 child appeals to an optional Level 1 parent appeal.
Its correctness statement would require the Level 7 local source guard
on the exact child claims, the inherited context and the checked child
forest, and would return `some parent` accepted in the same context with
the old clause's formula. `Level7.check_witness` currently proves the
existential conclusion used by the skeleton proof.

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level11.Split.Level7.Tests +Silmaril.Logic.Milawa.Level11.Split.IntegrationTests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Split/IntegrationTests.lean
```

[first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/split-first.lisp#L44-L135
[all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/split-all.lisp#L121-L228
[partition]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/partition.lisp#L260-L268
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L432-L501
[construction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split.lisp#L165-L260
[builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split-bldr.lisp#L47-L103
[cleaner]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L1280-L1304
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L316
