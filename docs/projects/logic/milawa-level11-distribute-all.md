# Milawa Level 11 DISTRIBUTE-ALL

Import `Silmaril.Logic.Milawa.Level11.Distribute.Thms` for the standalone
guard and checked backward compiler. The source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Source book][distribute] · [Milawa notice](../../../NOTICES/milawa/LICENSE.md)

## Source transition

Type 1 recognizes `NOT(EQUAL(variable, expression))`. Type 2 recognizes
`NOT(EQUAL(expression, variable))`. Both require the variable to be absent
from the expression's free variables. The source scans left to right for
the first type 1 literal across the entire clause. It repeats that scan for
type 2 only when type 1 has no match. `candidate_iff`, `first_iff`, and
`select_iff` characterize the shapes, first position, and priority.
[Type 1][type1] · [Type 2][type2] · [Search][search]

The selected substitution traverses every literal, including the selected
literal, and applies once to each whole-term match. Calls and lambda
actuals are traversed, and lambda bodies retain their scope. Each clause
produces exactly one clause at its original vector position.
[Free variables][termvars] · [Substitution][replace] · [Vector traversal][vector]

`GoalSpines` preserves the final atom of each clause because the source
allows dotted clause spines. A clause with no selected literal retains its
final atom. A replaced clause ends in NIL. `terms` projects to the shared
`Goals` used for proofs. `ofGoals` embeds ordinary NIL-terminated clauses.
The outer goal list is proper by construction. `sourceOk` implements the
record guard, which checks the method, NIL extras, and equality with the
entire distributed vector. `advance` implements the separate progress
test and fails on an empty or unchanged vector. The record guard also
accepts unchanged vectors when the exact equality holds.
[Skeleton shape][skeleton] · [Guard and progress][guard]

## Backward compilation

The source uses the FERTILIZE clause builder for both orientations and
passes an unselected clause's appeal through verbatim. The compiler calls
the checked `Fertilize.compileStepWith` on each selected clause and its
corresponding child appeal. It preserves the position of every appeal.
`compileClausesWith_position` states that each output comes from the clause
and child at that index. `compileClauseWith_unchanged` gives exact appeal
identity when no literal was selected.
`compileStepWith_complete` proves that an accepted record, the two
adjacent skeleton arity checks, the pinned environment, and a checked
current `GoalVector` suffice to produce a checked Level 1 vector for the
exact original goals in the same context. `compileStep_complete` also
covers the entry point that checks a supplied list of child appeals.
The guard is independent of compiler success.
[Clause builder][clause-builder] · [Vector compiler][compiler]

The exact builder environment checks first-match `EQUAL/2` and `NOT/1`,
the `axiom-reflexivity` axiom, and the following theorem memberships.
It shares the concrete table with the checked FERTILIZE compiler.
[Builder obligation chain][fertilize]

- `tactic.fertilize-lemma1-helper`
- `theorem-commutativity-of-pequal`
- `theorem-transitivity-of-pequal`
- `theorem-substitute-into-not-pequal`

The standalone interface consumes projected typed terms, clause spines,
and checked Level 1 appeals. The shared skeleton dispatcher can attach it
by supplying the adjacent goal records, the table facts, and the ordered
current vector. Raw Lisp decoding and historical tactic execution are
outside this interface.

## Verification

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level11.Distribute.Tests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Distribute/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Distribute.Tests'
```

The fixtures exercise both orientations, first-match priority, scoped
lambda replacement, non-NIL tail handling, duplicate unchanged positions,
bad extras, malformed clauses, wrong goal and child order, an unchecked
child, missing obligations, and first-binding arities.

| ACL2 source file | SHA-256 |
| --- | --- |
| `tactics/distribute-all.lisp` | `d89006c1bbd4745abde1f30c4aeb939c8ff3b24dcd855f3ff1680a4ff2ef3d1f` |
| `tactics/fertilize.lisp` | `c46f61fbf77435a924aac712c565722a861df73665b7531b15c5da716c12cbcd` |
| `tactics/skeletonp.lisp` | `ee9a31e26f6c490c95a41d126e10bc8d9f480dc98e9d8b30339d0d10d866be15` |
| `logic/terms.lisp` | `145434e59eb3abec1b3de18bbed8e73ae1e220eb4b26ed83791221f1d9c2705b` |
| `logic/replace-subterm.lisp` | `6d0c8e03467da62f0e206379d4dc66a35c5d31fc199031b3f2d3b03cf5c8dfa3` |

[distribute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp
[type1]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L64-L103
[type2]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L193-L232
[search]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L322-L391
[termvars]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L218-L252
[replace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/replace-subterm.lisp#L41-L83
[vector]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L477-L513
[skeleton]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/skeletonp.lisp#L64-L75
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L555-L588
[clause-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L414-L431
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L607-L660
[fertilize]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L298-L344
