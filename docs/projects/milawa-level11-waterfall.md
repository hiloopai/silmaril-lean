# Milawa Level 11 WATERFALL

Import `Silmaril.Logic.Milawa.Level11.Waterfall.Thms` for the standalone
Boolean guard and ordered Level 1 witness. The source pin is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The executable strategy slice
covers STOP, SPLIT, NOLIFT-SPLIT, and UREWRITE in the pinned Level 9
live fragment. Reached CREWRITE and CREWRITE-ONCE are gated.
[Source](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp) ·
[Milawa notice](../../NOTICES/milawa/LICENSE.md)

## Records and acceptance

The node encoding is `((method . clause) extras . substeps)`.
`Waterstep.shapeOk` checks nonempty clauses and term syntax recursively
on the typed tree. Method symbols and proper clause lists are typed.
The shape recognizer leaves extras and the final atom of each record
spine unconstrained. The decoder takes a term decoder and retains those
final atoms so recomputation can compare full records. The ACL2 shape
predicate also reads through an atomic node cdr using total CAR and
CDR. The typed short record preserves that cdr and projects NIL extras
and substeps for local STOP validation. It cannot equal a record emitted
by the source constructor.
[Shape and constructor][record]

`Extras.decode` checks the exact proper seven-field tuple
`(wsteps theoryname strategy maxdepth windex ufastp cfastp)`. The
theory name is a symbol, maxdepth and world index are naturals, and
both flags are NIL or T. Strategy is an object. The recurrence inspects
its cons spine, skips unrecognized entries and stops at its final atom.
It checks zero depth before inspecting the current strategy entry.
A no-progress split proceeds through the remaining strategy at the
same depth. A progressing split restarts the original strategy for
each child at depth minus one. World `liftlimit` and `splitlimit`
populate the emitted split options. NOLIFT-SPLIT sets lift to false.
The producer uses the landed Level 7 construction for the exact
progress bit and ordered child clauses.
[Strategy recurrence][strategy] · [Level 7 split adapter](milawa-level11-split.md)

UREWRITE uses the shared checked forward producer before testing
progress. It compares the whole forward RHS with the old clause. An
unchanged supported result emits no node and continues the suffix at
the same depth. A changed result emits a UREWRITE node with one child
and runs the suffix on that residual at depth minus one. Failure to
compute a supported result gates the attempt.

The emitted extras are the proper triple `(theoryname ufastp traces)`.
The typed fast form represents the exact NIL trace slot. The slow form
retains the ordered `TraceRecord` list, including the full headers and
recursive fields. The raw projection recognizes the exact fast triple.
Raw slow trace decoding is outside this slice. The live proof uses the
recomputed slow traces in both modes. Full agreement with the separate
ACL2 fast evaluator remains a lower correspondence obligation.
[UREWRITE recurrence][strategy] · [Local guard and builder][urewrite-builder] ·
[Level 9 pin][mixed-lower]

`sourceOk_iff` exposes the method, tree shape, roots in old-goal order,
depth-first STOP frontier in current-goal order, progress as inequality
of the whole old and current vectors, and equality with the concretely
recomputed forest. Typed old clauses are already in their LIST-LIST-FIX
form. `World.resolve` checks every world and picks the first index match.
UREWRITE uses that world's ordered definitions and first matching theory
binding. `runForest_spec` proves that every emitted tree has exact root
order and validated STOP, SPLIT and UREWRITE transitions.
Caller-supplied child projections alone cannot satisfy this guard.
[Outer guard][guard] · [World lookup](milawa-world.md) ·
[Local transitions][local] · [Frontier collection][frontier]

## Ordered proof routing

`backward_witness` takes the Boolean source guard, recursive waterstep
term arities, the concrete inherited `Level9.Wrapper.SourceContext`, and a
checked `GoalVector` for the exact ordered STOP frontier. It returns a
same-context checked vector for the old goals and a `ForestRouting`
derivation. The arity predicate is separate, as in the source builder's
proof obligations. The Level 9 context supplies the inherited Level 7
split arities and registrations.
[Recursive arities][arity] · [Compiler correctness][compiler-correct] ·
[Level 7 obligations](milawa-level11-split.md#clause-builder-and-wrapper-facts)

- STOP uses the first checked appeal with the exact clause formula in
  the shared frontier proof pool. Repeated STOP clauses can select the
  same appeal, as in `logic.find-proof`. Empty extras and substeps are
  checked independently. [STOP guard and builder][stop-builder]
- SPLIT rebuilds each ordered substep before passing that exact proof row
  to the Level 7 existential witness for `clause.split-bldr`. A split
  with no residuals passes an empty vector. NOLIFT-SPLIT emits the same
  SPLIT tag with its false lift flag. The forest builder preserves
  root order and multiplicity. [SPLIT builder][split-builder] ·
  [Recursive compiler][compiler]
- UREWRITE builds its single substep first. The Level 9 forward builder
  consumes that actual checked appeal for the whole residual clause,
  including obvious literal positions. The route records the selected
  world computation and the exact child passed to the builder. The
  parent appeal is checked in the original caller context.
  [UREWRITE builder][urewrite-builder] ·
  [Forward residual routing](milawa-level11-rewrite-partitions.md#mixed-unconditional-rewrite)

## Remaining live and dispatcher obligations

| Reached strategy entry | Exact pending attachment |
| --- | --- |
| CREWRITE and CREWRITE-ONCE | Obtain `rw.make-crewrite-clause-plan` in the selected world and theory, including the actual FAIL decision from comparing the reverse-ordered prime with the original and the empty prime on closure. FAIL advances the suffix at the same depth. A progressing plan is the node's extras. Its child roots are the optional prime followed by the ordered forced singleton clauses. The plan records the exact slow CCSteps or the NIL fast slot. CREWRITE restarts the full strategy at decreased depth. CREWRITE-ONCE continues the suffix at the same depth. The proof consumes the rebuilt prime when present, derives the ordered forces from the rebuilt singleton clauses, and calls `rw.crewrite-clause-plan-compiler`. [Plan producer][plan] · [Local guard][local] · [Conditional builder][crewrite-builder] |

The Level 10 plan guard validates a supplied row. The remaining
WATERFALL producer must distinguish the exact source FAIL decision from
a gated lower recurrence. The recursive conditional validator also
needs exact plan extras encoding and an ordered proof of the optional
prime and forced arguments. Reached UREWRITE rule restrictions and
general fast correspondence remain gated by the Level 9 producer scope.
[Lower recurrences](milawa-live-rewrite.md#remaining-source-recurrences) ·
[Conditional attachment #7114][conditional] · [General clausification #7094][forced]

The mixed dispatcher passes the envelope's actual world table into the
typed WATERFALL checks. It checks the recursive record arities and uses
the inherited Level 9 context to prove the ordered history witness. The
standalone executable history compiler keeps WATERFALL outside its runtime
scope. [Mixed dispatcher](milawa-level11-envelope.md#supported-tactics-and-typed-boundary)

## Verification

The fixture exercises a bounded split, nested strategy restart, a closed
zero-child split and repeated STOP claims with distinct appeal methods.
It checks first-match world selection, invalid shadowed worlds, exact
root and frontier order, raw extras and spine shape, wrong depth,
unsupported conditional rewrite attempts and a forged rewrite row. The
mixed UREWRITE fixture covers both modes, suffix continuation and
depth, no-progress continuation into NOLIFT-SPLIT, first-match worlds,
malformed traces, extra children and reordered frontier claims.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level11.Waterfall.Tests +Silmaril.Logic.Milawa.Level11.Split.IntegrationTests +Silmaril.Logic.Milawa.Level11.Wrapper.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Waterfall/Tests.lean
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Waterfall.Tests
lake build --wfail +Silmaril.Logic.Milawa.Level11.Mixed.WaterfallUrewriteTests
```

Pinned `books/projects/milawa/ACL2/tactics/waterfall.lisp` SHA-256 is
`323a39e77e9d4f9e8936b38b3739cf5d2c488f37408c48584b8729b1a323f3c5`.

[record]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L205-L324
[mixed-lower]: https://github.com/hiloopai/silmaril-lean/tree/72060e509cd015f41c352edf31809e66b057ffc2
[arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L434-L462
[local]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L568-L719
[strategy]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L789-L938
[frontier]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1257-L1285
[stop-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1404-L1446
[urewrite-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1452-L1472
[crewrite-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1529-L1553
[split-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1610-L1627
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1677-L1738
[compiler-correct]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1804-L1875
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1892-L1923
[plan]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L97-L152
[live]: https://github.com/hiloopai/silmaril-lean/pull/7111
[conditional]: https://github.com/hiloopai/silmaril-lean/pull/7114
[forced]: https://github.com/hiloopai/silmaril-lean/pull/7094
[common]: https://github.com/hiloopai/silmaril-lean/pull/7106
