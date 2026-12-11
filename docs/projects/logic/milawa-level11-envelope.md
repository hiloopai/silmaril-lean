# Milawa Level 11 cumulative envelope

Import `Silmaril.Logic.Milawa.Level11.Mixed.Thms` for the cumulative typed
checker and its soundness contract. `Level11.Envelope.Thms` exposes the
outer and static source gates and the predecessor projection.
The pin is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Level 11 wrapper][wrapper] · [Level 10 wrapper](milawa-levels-9-10-wrappers.md) · [Source notice](../../../NOTICES/milawa/LICENSE.md)

## Outer check

The Level 11 appeal has tag `LEVEL11.PROOFP`, an empty ordinary child list,
and the decoded extras triple `(defs worlds core)`. The static contract
checks the context and both environment lists. It then requires a shaped
core appeal, exact equality of the outer claim and core conclusion, and
the auxiliary check on the same core, worlds, definitions, and context.
`proofp_iff` states this typed condition. The source adapter supplies the
all-worlds argument to the envelope. [Outer and static checks][wrapper] · [Adapter][adapter]

| Component | Checked condition |
| --- | --- |
| Axioms and theorems | Exact formula membership in the separate live tables. The complete ordered inventories are `Source.axiomGates` and `Source.theoremGates`. |
| Arity map | A typed pair spine represents `MAPP`. The first bindings must provide `IF/3`, `EQUAL/2`, `IFF/2`, `NOT/1`, `ORDP/1`, `ORD</2`, `CAR/1`, `CDR/1`, `CONSP/1`, and `CONS/2`, in source check order. |
| Envelope definitions | Each definition has the source equation shape and a scoped body. Its formula checks against the live arity table and is in the live axioms. The supplied definition spine is distinct from `Context.definitions`. |
| Worlds | Every entry, including a later entry with a shadowed index, passes the shared shape, arity and environment predicates. Rule formulas belong to the live theorems and world definitions to the live axioms. World index lookup keeps first match. |

The fast source arity and environment checks reduce to direct membership
and first-lookup conditions on the typed input. `staticChecks_iff` uses
the existing definition and world contracts. Those contracts include the
requirements of the actual envelope data, beyond the ten fixed arities.
[Shared world predicates](milawa-world.md) · [Fast arity and subset reductions](milawa-levels-9-10-wrappers.md#wrapper-scope)

## Cumulative registrations

The source registers `tactic.compile-skeleton` and `level10.step-okp`.
The former follows `tactic.compile-skeleton-step` through its 20
named compiler registrations, including both skip variants. Unregistered
primitive leaf calls contribute empty lists. The pinned supporting
books are read before the level books. The expansion follows the
local-then-inherited order in `defderiv`, explicit extra entries and
builder order in `defobligations`, and the source's rule that retains
the last occurrence of a repeated entry. [Dispatch][dispatch] · [Skeleton registrations][register] · [Registration tables][obligations] · [Deduplication][dedup]

| Registration | Axioms | Theorems |
| --- | ---: | ---: |
| Level 10 step | 7 | 42 |
| Skeleton compiler | 8 | 42 |
| Level 11 step | 8 | 43 |

The cumulative additions are `AXIOM-CONS-OF-CAR-AND-CDR` and
`TACTIC.FERTILIZE-LEMMA1-HELPER`. The latter is the formula
`NOT(EQUAL(X,Y)) ≠ NIL ∨ X = Y` in the exact source association.
`ContextDelta` contains these two memberships and the six added arities.
`checkContext_iff_level10` proves equivalence to Level 10's gate and that
delta. The ordered source inventory is independently extracted and
compared to the Lean lists by kernel equality. [Cons axiom][cons] · [Fertilize theorem][fertilize]

## Skeleton step boundary

`TACTIC.COMPILE-SKELETON` takes a projected trace with an ordered goal
vector on every record. Its skeleton gate checks the goal-clause shape,
the supplied transition guard on each row and the live worlds, all
history goal arities, and the tactic extras environment on each row.
It then compares the claim to the original clause formulas by membership
and compares the child conclusions to the entire current clause-formula
vector by equality, preserving order and multiplicity. The world list is
visible to the transition guard. The independent extras environment
reads term arities or the live tables for the `USE` appeal.
[Local source guard][local] · [Skeleton shape][shape] · [History arities][arity]

| Environment dispatch | Checked projected data |
| --- | --- |
| GENERALIZE-FIRST and GENERALIZE-ALL | The supplied expression's arities. |
| FERTILIZE | The target and replacement arities. |
| CONDITIONAL-EQSUBST and CONDITIONAL-EQSUBST-ALL | The hypothesis and both endpoints' arities. |
| INDUCT | Measure, ordered test terms, and all substitution range terms in every group. |
| USE | The supplied base proof in the same live context. |
| Other tags and initial record | The source environment-success branch. |

`EnvironmentRow.check_iff` and `Trace.envOk_iff` relate the Boolean
environment checks to per-entry facts. The concrete history projection preserves every ordered goal vector and
tactic payload. `compilerSkeletonOk_iff` proves agreement with the
typed history guard. The six supported world steps preserve the goals,
and the outer checker validates every world in the input list.
[Environment dispatch][env] · [History dispatch][steps] · [World steps][world]

## Concrete predecessor and checked witnesses

`proofp_level10_iff` compares the outer gates with the same auxiliary
checker on both sides. It preserves the original context, core, claim,
ordered envelope definitions and worlds, and states the extra Level 11
facts needed for the reverse direction. `Mixed.proofp_level10` specializes
the projection to the concrete Level 10 checker.

For inherited methods, `Mixed.sourceStep` forwards the original Level 10
extras unchanged. Descent uses the active Level 11 checker, including under
an inherited parent. The Level 10 one-step theorem uses the live caller
tables and the ordered immediate child derivations. Level 8 GROUND reads
the envelope definitions. The inherited Level 10 compiler FAIL arm
returns its single checked child for the original clause. The world
rewrite guards select the first world
at the named index and read that world's ordered definition spine.
The separate executable `Level11.Wrapper` also checks `ctx.definitions`;
`SourceContext.localStaticOk` takes that additional fact explicitly.

For a skeleton method, live table membership and first-match arities
supply the INDUCT, FERTILIZE, conditional substitution, ELIM, SPLIT,
CLEANUP and USE facts. `Mixed.skeleton_witness` reifies checked Level 1
children in their exact order, runs the ordered history witness theorem,
and selects a checked proof from the original goal vector. Both SPLIT
variants and WATERFALL split nodes use Level 7 witnesses. WATERFALL
reads the same live world table as the mixed envelope. It checks
recursive waterstep arities, routes the STOP frontier, and uses Level 9
for each UREWRITE child. Its conditional nodes and both standalone
CREWRITE variants use the cumulative Level 10 context and checked
records. The formula compiler derives their forced arguments from
the exact ordered clause suffix.
Both UREWRITE variants use the cumulative Level 9 context and the checked
forward residual for each rewritten row. These cases use the existential
history theorem.
[WATERFALL source and witness](milawa-level11-waterfall.md) ·
[UREWRITE proof routing](milawa-level11-rewrite-partitions.md#mixed-unconditional-rewrite) ·
[CREWRITE proof routing](milawa-level11-rewrite-partitions.md#mixed-conditional-rewrite)

`Mixed.check_witness` takes only concrete acceptance and returns a checked
Level 1 witness in the original context. `Mixed.check_sound` then applies
Level 1 soundness with the usual interpretation premises.

## Supported tactics and typed boundary

[Concrete dispatcher audit and delivery pins](milawa-level11-delivery.md)

| Status | Tactic tags |
| --- | --- |
| Checked goal-changing history | `CLEANUP`, `USE`, `GENERALIZE-FIRST`, `GENERALIZE-ALL`, `INDUCT`, `FERTILIZE`, `CONDITIONAL-EQSUBST`, `CONDITIONAL-EQSUBST-ALL`, `ELIM-FIRST`, `ELIM-ALL`, `DISTRIBUTE-ALL`, `SPLIT-FIRST`, `SPLIT-ALL`, `WATERFALL` with STOP/SPLIT/NOLIFT-SPLIT and restricted UREWRITE, CREWRITE and CREWRITE-ONCE, and both FIRST and ALL variants of `UREWRITE` and `CREWRITE` for the restricted live producers |
| Checked goal-preserving world history | `SIMPLE-CHANGE-WORLD`, `E/D`, `CREATE-THEORY`, `RESTRICT`, `UPDATE-NOEXEC`, `CHEAPEN` |
| Outside the typed history grammar | `SKIP-FIRST`, `SKIP-ALL` |

The pinned executable transition recognizer and compiler include the
skip tags. Their branches are commented out in the Milawa export bodies,
and the cumulative registration inventory retains their obligations. Unsupported or undecoded payloads have no
accepted typed constructor. `Mixed.Extras.malformed` rejects, as does a
skeleton payload attached to an inherited method. The exactness results
apply to decoded typed data. Raw tuple and symbol decoding and non-NIL
atomic list tails are outside the checker. The inherited rewriting
branches retain the concrete predecessor's restricted live plan and
trace coverage. Reached WATERFALL attempts outside the supported
producer and plan constructor scopes reject.
[WATERFALL scope](milawa-level11-waterfall.md#remaining-live-and-dispatcher-obligations) ·
[History dispatch][steps] · [Compiler dispatch][compile-step]

## Verification

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level11.Envelope.Tests \
  +Silmaril.Logic.Milawa.Level11.Mixed.Tests +Silmaril.Logic.Milawa.Level11.Mixed.CrewriteTests \
  +Silmaril.Logic.Milawa.Level11.Mixed.UrewriteTests \
  +Silmaril.Logic.Milawa.Level11.Mixed.WaterfallUrewriteTests \
  +Silmaril.Logic.Milawa.Level11.Mixed.WaterfallCrewriteTests
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Logic/Milawa/Level11/Mixed/UrewriteTests.lean
```

| Pinned file relative to `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `levels/level11.lisp` | `25453e76f9a639a0682984d3d6efb8e30004c8cb380edf5ddc8eeb7f74fb238f` |
| `tactics/compiler.lisp` | `6adf6485ef176ce5c310d8b890797a45245a131242ec81654309257d0bf60a15` |
| `tactics/skeletonp.lisp` | `ee9a31e26f6c490c95a41d126e10bc8d9f480dc98e9d8b30339d0d10d866be15` |
| `tactics/world-check.lisp` | `b8671a0b174de0b8ef689a74116daa6592703461293e161f1f17db71d21f83c5` |
| `tactics/fertilize.lisp` | `c46f61fbf77435a924aac712c565722a861df73665b7531b15c5da716c12cbcd` |
| `tactics/induct.lisp` | `64db7648aef30a8beb3620895fc7c6d822cff033c6fa47a14631a55ffd1a2bfb` |
| `tactics/use.lisp` | `c937156e4e81578a667fd7a00469393a6d1734a11337b7d3b905d015d8e570c9` |
| `tactics/conditional-eqsubst.lisp` | `0cb7468e042573e71879aa1467751ec88373a1389479c58109be4aa77cfdd88f` |
| `tactics/conditional-eqsubst-all.lisp` | `a43e0e7063a55c41a4cfef239525fd40ae9a28f47b0108a5dc6bd581b645fd18` |
| `build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `defderiv/context.lisp` | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| `defderiv/defderiv.lisp` | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |
| `utilities/utilities.lisp` | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |

[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L41-L57
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L316
[adapter]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L336-L342
[register]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L480-L502
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L971-L993
[dedup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L1606-L1618
[cons]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L92-L94
[fertilize]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L197-L222
[local]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L696-L714
[shape]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/skeletonp.lisp#L66-L77
[arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/skeletonp.lisp#L250-L258
[env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L344-L366
[steps]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L309-L341
[world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L129-L159
[compile-step]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L403-L502
