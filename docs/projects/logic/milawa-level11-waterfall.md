# Milawa Level 11 WATERFALL

Import `Silmaril.Logic.Milawa.Level11.Waterfall.Thms` for the standalone
Boolean guard and ordered Level 1 witness. The source pin is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The executable strategy slice
covers STOP, SPLIT, NOLIFT-SPLIT, and the restricted live UREWRITE,
CREWRITE and CREWRITE-ONCE paths at the confirmed #7116 pin.
[Source](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp) ·
[Milawa notice](../../../NOTICES/milawa/LICENSE.md)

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
[Levels 9–10 pin][mixed-lower]

### Conditional plan constructor

`Rewrite.Conditional.TacticPlan.make` projects `RW.MAKE-CREWRITE-CLAUSE-PLAN`
from the computed Level 10 sweep in the first matching world and theory.
`project_spec` records the exact typed fields. The fast slot is NIL and
the slow slot retains the complete reverse-order typed CCStep list.
`Level10.Live.Fast.summary_of_compute` relates the shared observation to
the lower typed fast fold. The stored prime is empty on closure and stays
in reverse processing order when open. The constructor reverses it only
for the progress comparison with the original. The force vector retains
last occurrences in source order, including forces produced before a
later closing step.

The constructor checks the concrete plan guard before classification.
`failed_spec` identifies a checked sweep whose forward result equals the
original. Such a FAIL emits no WATERFALL node and advances the strategy
suffix at the same depth. A gated or uncertifiable computation returns
`none` and aborts the forest. A progressing plan emits a CREWRITE node
for either strategy tag, with its optional prime followed by the
singleton clauses for that plan's ordered forces. CREWRITE restarts the
full strategy at depth minus one. CREWRITE-ONCE advances the suffix at
the same depth. The two recurrences are structural on depth and suffix.
[Plan constructor][plan] · [Strategy recurrence][strategy] ·
[Typed fast fold](milawa-level10-fast-guard.md)

`sourceOk_iff` exposes the method, tree shape, roots in old-goal order,
depth-first STOP frontier in current-goal order, progress as inequality
of the whole old and current vectors, and equality with the concretely
recomputed forest. Typed old clauses are already in their LIST-LIST-FIX
form. `World.resolve` checks every world and picks the first index match.
UREWRITE uses that world's ordered definitions and first matching theory
binding. `runForest_spec` proves that every emitted tree has exact root
order and validated STOP, SPLIT, UREWRITE and CREWRITE transitions.
Caller-supplied child projections alone cannot satisfy this guard.
[Outer guard][guard] · [World lookup](milawa-world.md) ·
[Local transitions][local] · [Frontier collection][frontier]

## Ordered proof routing

`backward_witness` takes the Boolean source guard, recursive waterstep
term arities, the inherited rewrite tables, the formula-compiler facts
when any conditional row has forces, and a checked `GoalVector` for
the exact ordered STOP frontier. It returns a
same-context checked vector for the old goals and a `ForestRouting`
derivation. The arity predicate is separate, as in the source builder's
proof obligations. The cumulative wrapper projects the rewrite tables,
the inherited Level 7 registrations and the formula-compiler facts
from concrete acceptance.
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

- CREWRITE recursively builds the optional prime and the forced clause
  children in record order. The shared formula compiler derives each
  forced formula from its own checked singleton clause. The Level 10
  builder receives the actual residual appeal followed by the derived
  forced appeals and returns a parent checked in the caller context.
  `CrewriteRouting` records the exact split, lowering and builder result.
  [Local guard][local] · [Conditional builder][crewrite-builder] ·
  [General clausification #7094][forced]

## GROUND outcomes

The verified #7116 delivery pin is `2dd035607c7c2f338b0a1482b4049f0f199c36a6`.
The GROUND runtime repair entered at `f1bf556f94e8eeac95ee07345b96efaa4834aa67`.
The former Level 11 scope guard scanned the input clause, the entire
selected definition spine and all ordinary rule terms in the selected
theory. This screened out additions that the runtime could evaluate
successfully and additions the runtime never reached. Both standalone
rewrite pairs and WATERFALL now pass typed terms to the same checked
lower producers. `World.resolve` checks the supplied world table and
selects its first matching index. `Level9.Mixed.worldContext` uses that
world's ordered definition spine with the caller's proof tables.
[Selected world and theory](milawa-world.md) · [Confirmed lower interface][pin-coordination]

`GroundRuntime.attempt` returns `some (some value)` for a checked
value, `some none` for an ordinary miss, and `none` for a reached hard
error. `attempt_join` preserves the landed evaluator's value
projection. `attempt_call` follows eager argument order, including
the rest of the arguments after an ordinary miss. After receiving all
values it dispatches the primitive or checks the first matching
definition and evaluates its substituted body at lower depth.
`attempt_add` gives the exact 2³⁰ boundary on the two evaluated NFIX
operands. `attempt_lambda` applies the same eager rule to actuals and
uses lower depth for the body. `attempt_if` follows just the selected
arm after a successful test. These equations apply within the typed
arity and groundness checks. [Pinned evaluator][ground-evaluator] ·
[Pinned arithmetic primitive][ground-add]

`tryGround_attempt` preserves that outer abort once evaluation is
reached and checks the selected definitions, arities, groundness,
positive depth and NOEXEC setting. The live rewriters bind its outer
result before testing for a miss. This includes nested argument
rewrites, recursive rewrites of matched rule RHSs, and conditional
relief of instantiated ground hypotheses. `relieveHyp_ground_abort`
checks that ground relief propagates an error before assumptions,
backchaining or forcing. `scan_urewrite_abort` and
`scan_crewrite_abort` propagate a failed lower computation without
running the suffix. `scan_urewrite_unchanged` and
`scan_crewrite_fail` give the same-depth continuation on an unchanged
checked result. `TacticPlan.failed_spec` identifies the successful
checked sweep and exact unchanged forward clause behind that FAIL.
A supplied compiler FAIL follows its separate entry point.
[UREWRITE recurrence][ground-urewrite] · [CREWRITE recurrence][ground-crewrite] ·
[Conditional relief][ground-relief]

## Remaining live and dispatcher obligations

The lower cache correction admits the checked capped-forcing case.
General correspondence with ACL2's separate fast evaluator and raw
decoding of conditional plan records and UREWRITE slow traces remain
open. The fast correspondence must match the reached ground calls,
branch outcomes, residuals, ordered force occurrences and cache
decisions at every todo/done step. [Lower evaluator obligations](milawa-level10-fast-guard.md#remaining-evaluator-correspondence)

The mixed dispatcher passes the envelope's actual world table into the
typed WATERFALL checks. It checks the recursive record arities and uses
the inherited Level 10 context and ordered forced-clause bridge. The
standalone executable history compiler keeps WATERFALL outside its runtime
scope. [Mixed dispatcher](milawa-level11-envelope.md#supported-tactics-and-typed-boundary)

## Verification

The fixture exercises a bounded split, nested strategy restart, a closed
zero-child split and repeated STOP claims with distinct appeal methods.
It checks first-match world selection, invalid shadowed worlds, exact
root and frontier order, raw extras and spine shape, wrong depth,
a forged rewrite row and malformed raw extras. The mixed rewrite fixtures
cover both modes, exact suffix and restart behavior, FAIL continuation
into NOLIFT-SPLIT, first-match worlds, open and closed conditional rows,
forces surviving closure, reordered child claims, corrected capped
forcing, and GROUND regressions for evaluated operands, nested terms,
first matching definitions, ordinary rule RHSs and hypotheses, lazy
IF, and ordinary miss versus hard error before a viable split suffix.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level11.Waterfall.Tests +Silmaril.Logic.Milawa.Level11.Split.IntegrationTests +Silmaril.Logic.Milawa.Level11.Wrapper.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Waterfall/Tests.lean
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Waterfall.Tests
lake build --wfail +Silmaril.Logic.Milawa.Level11.Mixed.WaterfallUrewriteTests \
  +Silmaril.Logic.Milawa.Level11.Mixed.WaterfallCrewriteTests \
  +Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Tests
```

Pinned `books/projects/milawa/ACL2/tactics/waterfall.lisp` SHA-256 is
`323a39e77e9d4f9e8936b38b3739cf5d2c488f37408c48584b8729b1a323f3c5`.

[record]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L205-L324
[mixed-lower]: https://github.com/hiloopai/silmaril-lean/tree/2dd035607c7c2f338b0a1482b4049f0f199c36a6
[pin-coordination]: https://github.com/hiloopai/silmaril-lean/pull/7116#issuecomment-7342886538
[ground-evaluator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator.lisp#L66-L144
[ground-add]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/primitives.lisp#L190-L205
[ground-urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite.lisp#L45-L142
[ground-crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L343-L422
[ground-relief]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L565-L613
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
